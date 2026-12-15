import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TruthMines.QuquartPPTSchmidtNumber.TwoByFourSchurReduction

/-!
# Kernel-PT Hahn–Banach Separation and Full-PT-Rank Descent for `2 ⊗ 4` Schur-Graph Dilations

Tightens the unconditional `2 ⊗ 4` minimum-trace PPT descent reduction of Yang–Leung–Tang
Question 3.9 (`TwoByFourSchurReduction.lean`) in two load-bearing steps:

1. **Full-PT-Rank Rank-1 Descent (`exists_schurGraphDilate_rankOne_ppt_descent_of_pt_posDef`)**:
   for every entangled `τ ∈ PPT(2, 4)` whose partial transpose `τ^{T_B}` is strictly positive
   definite (covering all biranks `(5, 8)`, `(6, 8)`, `(7, 8)`, `(8, 8)`), rank-nullity on the
   `≥ 5`-dimensional range of `τ` into `ℂ⁴` produces an explicit rank-1 PPT descent
   `σ = ε • pureProj y` with `InSchmidtCone 2 (schurGraphDilate D σ)` and `IsPPT (τ - σ)`.

2. **Hahn–Banach Kernel-PT Separation (`exists_ppt_descent_of_forall_ker_pt_witness_neg`)**:
   for every entangled `τ ∈ PPT(2, 4)` with singular partial transpose (`ker(τ^{T_B}) ≠ 0`),
   compactness of the trace-normalized `InSchmidtCone 2 (schurGraphDilate D σ)` slice supported on
   `range(τ)` plus Frobenius closest-point separation on `ker(τ^{T_B})` shows that PPT descent
   exists if (and only if) every nonzero PSD `Q₀` supported in `ker(τ^{T_B})` has a vector
   `y ∈ range(τ)` with `HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec y)` and
   `Re ⟨y, Q₀^{T_B} y⟩ < 0`.

3. **Master Reduction (`qutritQuquartQuestion39_of_forall_ker_pt_witness_neg`)**:
   reduces all of Yang–Leung–Tang Question 3.9 (`QutritQuquartTwoPositiveMapsDecomposable` and
   `¬ QutritQuquartPPTSchmidtNumberThree`) unconditionally to that single kernel-PT negativity
   criterion on singular-PT entangled `2 ⊗ 4` PPT states.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Elementary compactness and range-domination helpers for PSD matrices -/

/-- Squared Euclidean norm `∑ i, ‖x i‖²` on `α → ℂ`. -/
def vecNormSq {α : Type*} [Fintype α] (x : α → ℂ) : ℝ :=
  ∑ i : α, Complex.normSq (x i)

theorem vecNormSq_nonneg {α : Type*} [Fintype α] (x : α → ℂ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem vecNormSq_eq_zero_iff {α : Type*} [Fintype α] (x : α → ℂ) :
    vecNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (x j)).mp h i
      (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  · rintro rfl
    simp [vecNormSq]

theorem vecNormSq_smul {α : Type*} [Fintype α] (c : ℂ) (x : α → ℂ) :
    vecNormSq (c • x) = Complex.normSq c * vecNormSq x := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

theorem star_dotProduct_self_re {α : Type*} [Fintype α] (z : α → ℂ) :
    (star z ⬝ᵥ z).re = vecNormSq z := by
  simp only [dotProduct, Pi.star_apply, vecNormSq, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

theorem continuous_vecNormSq {α : Type*} [Fintype α] :
    Continuous (vecNormSq (α := α)) := by
  unfold vecNormSq
  exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

theorem isCompact_unitVecSphere {α : Type*} [Fintype α] :
    IsCompact {x : α → ℂ | vecNormSq x = 1} := by
  have hclosed : IsClosed {x : α → ℂ | vecNormSq x = 1} :=
    isClosed_eq continuous_vecNormSq continuous_const
  have hsub : {x : α → ℂ | vecNormSq x = 1} ⊆ Metric.closedBall (0 : α → ℂ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : ‖x i‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← hx]
      exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (x j)) (Finset.mem_univ i)
    nlinarith [norm_nonneg (x i)]
  exact (isCompact_closedBall (0 : α → ℂ) 1).of_isClosed_subset hclosed hsub

theorem continuous_quadForm_re {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    Continuous fun x : α → ℂ => (star x ⬝ᵥ M.mulVec x).re := by
  have h : (fun x : α → ℂ => (star x ⬝ᵥ M.mulVec x).re) =
      fun x => ∑ i : α, ∑ j : α, (star (x i) * (M i j * x j)).re := by
    ext x
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  rw [h]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact Complex.continuous_re.comp
    ((Complex.continuous_conj.comp (continuous_apply i)).mul
      (continuous_const.mul (continuous_apply j)))

theorem isHermitian_real_smul {α : Type*} {B : Matrix α α ℂ} (hB : B.IsHermitian) (r : ℝ) :
    ((r : ℂ) • B).IsHermitian := by
  change ((r : ℂ) • B)ᴴ = (r : ℂ) • B
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hB.eq]

theorem star_dotProduct_mulVec_im_eq_zero_of_isHermitian {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hM : M.IsHermitian) (v : α → ℂ) :
    (star v ⬝ᵥ M.mulVec v).im = 0 := by
  have hstar : star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul',
      star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : star (M j i) = M i j := by
      have := congr_fun (congr_fun hM.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hji]; ring
  have him : (star (star v ⬝ᵥ M.mulVec v)).im = -(star v ⬝ᵥ M.mulVec v).im := Complex.conj_im _
  rw [hstar] at him
  linarith

theorem posSemidef_mulVec_eq_zero_of_quad_zero {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) {x : α → ℂ}
    (hx : (star x ⬝ᵥ A.mulVec x).re = 0) : A.mulVec x = 0 := by
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
  ext i
  by_contra hne
  let y : α → ℂ := Pi.single i (A.mulVec x i)
  have hdot_xy : (star x ⬝ᵥ A.mulVec y).re = Complex.normSq (A.mulVec x i) := by
    have h1 : star x ⬝ᵥ A.mulVec y = star (A.mulVec x) ⬝ᵥ y := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
        star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hab : star (A a b) = A b a := by
        have := congr_fun (congr_fun hA.isHermitian.eq b) a
        simpa [Matrix.conjTranspose_apply] using this
      rw [hab]; ring
    rw [h1]
    simp only [dotProduct, Pi.star_apply, y]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply]; ring
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hdot_yx : (star y ⬝ᵥ A.mulVec x).re = Complex.normSq (A.mulVec x i) := by
    simp only [dotProduct, Pi.star_apply, y]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply]; ring
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hpos : 0 < Complex.normSq (A.mulVec x i) := Complex.normSq_pos.mpr hne
  let b : ℝ := (star y ⬝ᵥ A.mulVec y).re
  have hb : 0 ≤ b := (Complex.nonneg_iff.mp (hquad y)).1
  let t : ℝ := -Complex.normSq (A.mulVec x i) / (b + 1)
  have ht_neg : t < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hq : 0 ≤ (star (x + (t : ℂ) • y) ⬝ᵥ A.mulVec (x + (t : ℂ) • y)).re :=
    (Complex.nonneg_iff.mp (hquad (x + (t : ℂ) • y))).1
  have hexp : (star (x + (t : ℂ) • y) ⬝ᵥ A.mulVec (x + (t : ℂ) • y)).re =
      (star x ⬝ᵥ A.mulVec x).re + t * (star x ⬝ᵥ A.mulVec y).re +
        t * (star y ⬝ᵥ A.mulVec x).re + t ^ 2 * b := by
    have hst : star (x + (t : ℂ) • y) = star x + (t : ℂ) • star y := by
      ext j; simp
    rw [hst, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, b]
    ring
  rw [hexp, hx, hdot_xy, hdot_yx] at hq
  have hlt : 0 + t * Complex.normSq (A.mulVec x i) + t * Complex.normSq (A.mulVec x i) +
      t ^ 2 * b < 0 := by
    have h1 : t * (b + 1) = -Complex.normSq (A.mulVec x i) := by
      dsimp [t]; field_simp [ne_of_gt (by linarith : (0 : ℝ) < b + 1)]
    nlinarith [sq_nonneg t]
  linarith

/-- If `A` is PSD and `B` is Hermitian with `Re ⟨x, B x⟩ < 0` on every nonzero `x ∈ ker(A)`,
then `A - ε • B` is PSD for some `ε > 0`. In particular, when `A` is strictly positive definite
(`ker A = 0`), the hypothesis holds vacuously. -/
theorem exists_pos_smul_sub_posSemidef_of_ker_negDef {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian)
    (hker : ∀ x : α → ℂ, x ≠ 0 → A.mulVec x = 0 → (star x ⬝ᵥ B.mulVec x).re < 0) :
    ∃ ε : ℝ, 0 < ε ∧ (A - (ε : ℂ) • B).PosSemidef := by
  have hAquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ x : α → ℂ, vecNormSq x = 1 ∧
      (star x ⬝ᵥ A.mulVec x).re < (1 / ((n : ℝ) + 1)) * (star x ⬝ᵥ B.mulVec x).re := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot := hno (1 / ((n : ℝ) + 1)) hε
    have hHerm : (A - (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • B)).IsHermitian :=
      hA.isHermitian.sub (isHermitian_real_smul hB _)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hnot
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot hHerm
    have hv_ne : v ≠ 0 := by
      rintro rfl
      simp at hv
    have hv_norm_pos : 0 < vecNormSq v :=
      lt_of_le_of_ne (vecNormSq_nonneg v) fun h => hv_ne ((vecNormSq_eq_zero_iff v).mp h.symm)
    let r : ℝ := Real.sqrt (vecNormSq v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_norm_pos
    let x : α → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
    refine ⟨x, ?_, ?_⟩
    · rw [vecNormSq_smul, Complex.normSq_ofReal]
      have hr2 : r * r = vecNormSq v := Real.mul_self_sqrt (le_of_lt hv_norm_pos)
      field_simp [ne_of_gt hr_pos]
      linarith
    · have hv_re : (star v ⬝ᵥ (A - (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • B)).mulVec v).re < 0 := by
        have him := star_dotProduct_mulVec_im_eq_zero_of_isHermitian hHerm v
        by_contra hge
        push Not at hge
        exact hv (Complex.nonneg_iff.mpr ⟨hge, him.symm⟩)
      have hx_eq : (star x ⬝ᵥ (A - (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • B)).mulVec x).re =
          (r⁻¹ * r⁻¹) * (star v ⬝ᵥ (A - (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • B)).mulVec v).re := by
        have hstar_smul : star x = ((r⁻¹ : ℝ) : ℂ) • star v := by
          ext i; simp [x]
        have hmul_x : (A - (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • B)).mulVec x =
            ((r⁻¹ : ℝ) : ℂ) • (A - (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • B)).mulVec v := by
          dsimp [x]; exact Matrix.mulVec_smul _ _ _
        rw [hstar_smul, hmul_x, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← Complex.ofReal_mul]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hx_neg : (star x ⬝ᵥ (A - (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • B)).mulVec x).re < 0 := by
        rw [hx_eq]
        exact mul_neg_of_pos_of_neg (by positivity) hv_re
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx_neg
      linarith
  choose x hx_norm hx_lt using hex
  obtain ⟨x₀, hx₀_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_unitVecSphere.tendsto_subseq (fun n => hx_norm n)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have : vecNormSq x₀ = 0 := (vecNormSq_eq_zero_iff x₀).mpr h0
    have h1 : vecNormSq x₀ = 1 := hx₀_mem
    linarith
  have hA_tendsto : Filter.Tendsto (fun n => (star (x (φ n)) ⬝ᵥ A.mulVec (x (φ n))).re)
      Filter.atTop (nhds (star x₀ ⬝ᵥ A.mulVec x₀).re) :=
    (continuous_quadForm_re A).continuousAt.tendsto.comp hφ_tendsto
  have hB_tendsto : Filter.Tendsto (fun n => (star (x (φ n)) ⬝ᵥ B.mulVec (x (φ n))).re)
      Filter.atTop (nhds (star x₀ ⬝ᵥ B.mulVec x₀).re) :=
    (continuous_quadForm_re B).continuousAt.tendsto.comp hφ_tendsto
  have hinv_tendsto : Filter.Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)) Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun n : ℕ => (φ n : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      exact Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) h1
    exact tendsto_const_nhds.div_atTop hnat
  have hrhs_tendsto : Filter.Tendsto
      (fun n => (1 / ((φ n : ℝ) + 1)) * (star (x (φ n)) ⬝ᵥ B.mulVec (x (φ n))).re)
      Filter.atTop (nhds 0) := by
    simpa using hinv_tendsto.mul hB_tendsto
  have hA_le_zero : (star x₀ ⬝ᵥ A.mulVec x₀).re ≤ 0 :=
    le_of_tendsto_of_tendsto hA_tendsto hrhs_tendsto
      (Filter.Eventually.of_forall fun n => le_of_lt (hx_lt (φ n)))
  have hA_nonneg : 0 ≤ (star x₀ ⬝ᵥ A.mulVec x₀).re := (Complex.nonneg_iff.mp (hAquad x₀)).1
  have hA_zero_re : (star x₀ ⬝ᵥ A.mulVec x₀).re = 0 := le_antisymm hA_le_zero hA_nonneg
  have hAx₀ : A.mulVec x₀ = 0 := posSemidef_mulVec_eq_zero_of_quad_zero hA hA_zero_re
  have hB_pos_all : ∀ n : ℕ, 0 ≤ (star (x (φ n)) ⬝ᵥ B.mulVec (x (φ n))).re := by
    intro n
    have hAn : 0 ≤ (star (x (φ n)) ⬝ᵥ A.mulVec (x (φ n))).re :=
      (Complex.nonneg_iff.mp (hAquad (x (φ n)))).1
    have hlt := hx_lt (φ n)
    have hpos : (0 : ℝ) < 1 / ((φ n : ℝ) + 1) := by positivity
    nlinarith
  have hB_ge_zero : 0 ≤ (star x₀ ⬝ᵥ B.mulVec x₀).re :=
    ge_of_tendsto hB_tendsto (Filter.Eventually.of_forall hB_pos_all)
  linarith [hker x₀ hx₀_ne hAx₀]

/-- If `A` and `B` are PSD and `ker(A) ⊆ ker(B)`, then `A - ε • B` is PSD for some `ε > 0`. -/
theorem exists_pos_smul_sub_posSemidef_of_ker_subset {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ∀ x : α → ℂ, A.mulVec x = 0 → B.mulVec x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ (A - (ε : ℂ) • B).PosSemidef := by
  classical
  have hAquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
  have hBquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let e : α → ℝ := hA.isHermitian.eigenvalues
  have he_nonneg : ∀ i, 0 ≤ e i := hA.eigenvalues_nonneg
  have hspec_eq : A = U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := by
    have h := hA.isHermitian.spectral_theorem
    simpa [U, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  by_cases hall : ∀ i : α, e i = 0
  · have hA0 : A = 0 := by
      have hdiag : Matrix.diagonal (RCLike.ofReal ∘ e) = (0 : Matrix α α ℂ) := by
        ext i j; simp [Matrix.diagonal, hall]
      rw [hspec_eq, hdiag, Matrix.mul_zero, Matrix.zero_mul]
    have hB0 : B = 0 := by
      ext i j
      have hcol := hker (Pi.single j 1) (by rw [hA0, Matrix.zero_mulVec])
      have hi := congrFun hcol i
      simpa [Matrix.mulVec_single] using hi
    exact ⟨1, one_pos, by rw [hA0, hB0, smul_zero, sub_zero]; exact Matrix.PosSemidef.zero⟩
  · push Not at hall
    let S : Finset α := Finset.univ.filter fun i => 0 < e i
    have hS_ne : S.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hall
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, lt_of_le_of_ne (he_nonneg i₀) hi₀.symm⟩⟩
    let μ : ℝ := S.inf' hS_ne e
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    let M : ℝ := Real.sqrt (frobSq (toFlat B)) + 1
    have hM_pos : 0 < M := by
      have := Real.sqrt_nonneg (frobSq (toFlat B)); dsimp [M]; linarith
    refine ⟨μ / M, div_pos hμ_pos hM_pos, ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA.isHermitian.sub (isHermitian_real_smul hB.isHermitian _), fun x => ?_⟩
    let y : α → ℂ := Uᴴ.mulVec x
    let yS : α → ℂ := fun i => if i ∈ S then y i else 0
    let yK : α → ℂ := fun i => if i ∈ S then 0 else y i
    have hy_split : y = yS + yK := by
      ext i; by_cases hi : i ∈ S <;> simp [yS, yK, hi]
    let xS : α → ℂ := U.mulVec yS
    let xK : α → ℂ := U.mulVec yK
    have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
    have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
    have hx_split : x = xS + xK := by
      dsimp [xS, xK]
      rw [← Matrix.mulVec_add, ← hy_split]
      dsimp [y]
      rw [Matrix.mulVec_mulVec, hUUh, Matrix.one_mulVec]
    have hAxK : A.mulVec xK = 0 := by
      dsimp [xK]
      rw [hspec_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUhU, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
      have hdiag0 : (Matrix.diagonal (RCLike.ofReal ∘ e)).mulVec yK = 0 := by
        ext i
        rw [Matrix.mulVec_diagonal]
        by_cases hi : i ∈ S
        · simp [yK, hi]
        · have hei0 : e i = 0 :=
            le_antisymm (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
              (he_nonneg i)
          simp [yK, hi, hei0]
      rw [hdiag0, Matrix.mulVec_zero]
    have hBxK : B.mulVec xK = 0 := hker xK hAxK
    have hB_eq : star x ⬝ᵥ B.mulVec x = star xS ⬝ᵥ B.mulVec xS := by
      rw [hx_split, Matrix.mulVec_add, hBxK, add_zero]
      have hst : star (xS + xK) = star xS + star xK := by ext i; simp
      rw [hst, add_dotProduct]
      have hcross : star xK ⬝ᵥ B.mulVec xS = 0 := by
        have hsymm : star xK ⬝ᵥ B.mulVec xS = star (star xS ⬝ᵥ B.mulVec xK) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
            star_sum, star_mul', star_star]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hji : star (B i j) = B j i := by
            have := congr_fun (congr_fun hB.isHermitian.eq j) i
            simpa [Matrix.conjTranspose_apply] using this
          rw [hji]; ring
        rw [hsymm, hBxK, dotProduct_zero, star_zero]
      rw [hcross, add_zero]
    have hxS_norm : vecNormSq xS = vecNormSq yS := by
      rw [← star_dotProduct_self_re xS, ← star_dotProduct_self_re yS]
      congr 1
      dsimp [xS]
      have hstar : star (U.mulVec yS) ⬝ᵥ U.mulVec yS = star yS ⬝ᵥ (Uᴴ * U).mulVec yS := by
        calc star (U.mulVec yS) ⬝ᵥ U.mulVec yS
            = ∑ k : α, (∑ j : α, star (U k j) * star (yS j)) * (∑ i : α, U k i * yS i) := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul']
          _ = ∑ k : α, ∑ j : α, ∑ i : α, star (U k j) * star (yS j) * (U k i * yS i) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
          _ = ∑ j : α, ∑ k : α, ∑ i : α, star (U k j) * star (yS j) * (U k i * yS i) :=
              Finset.sum_comm
          _ = ∑ j : α, ∑ i : α, ∑ k : α, star (U k j) * star (yS j) * (U k i * yS i) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = star yS ⬝ᵥ (Uᴴ * U).mulVec yS := by
              simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun k _ => by ring
      rw [hstar, hUhU, Matrix.one_mulVec]
    have hB_bound : (star xS ⬝ᵥ B.mulVec xS).re ≤ M * vecNormSq yS := by
      rw [← hxS_norm]
      have hre_le : (star xS ⬝ᵥ B.mulVec xS).re ≤ ∑ i : α, ∑ j : α, ‖B i j‖ * (‖xS i‖ * ‖xS j‖) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        calc (star (xS i) * (B i j * xS j)).re
            ≤ ‖star (xS i) * (B i j * xS j)‖ := Complex.re_le_norm _
          _ = ‖xS i‖ * (‖B i j‖ * ‖xS j‖) := by simp
          _ = ‖B i j‖ * (‖xS i‖ * ‖xS j‖) := by ring
      have hcs : (∑ i : α, ∑ j : α, ‖B i j‖ * (‖xS i‖ * ‖xS j‖)) ^ 2 ≤
          (∑ p : α × α, ‖B p.1 p.2‖ ^ 2) * (∑ p : α × α, (‖xS p.1‖ * ‖xS p.2‖) ^ 2) := by
        rw [← Fintype.sum_prod_type fun p : α × α => ‖B p.1 p.2‖ * (‖xS p.1‖ * ‖xS p.2‖)]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : α × α => ‖B p.1 p.2‖) (fun p : α × α => ‖xS p.1‖ * ‖xS p.2‖)
      have hfrob : (∑ p : α × α, ‖B p.1 p.2‖ ^ 2) = frobSq (toFlat B) := by
        refine Finset.sum_congr rfl fun p _ => (Complex.normSq_eq_norm_sq _).symm
      have hsq : (∑ p : α × α, (‖xS p.1‖ * ‖xS p.2‖) ^ 2) = (vecNormSq xS) ^ 2 := by
        rw [Fintype.sum_prod_type]
        have h1 : (∑ i : α, ∑ j : α, (‖xS i‖ * ‖xS j‖) ^ 2) =
            (∑ i : α, ‖xS i‖ ^ 2) * (∑ j : α, ‖xS j‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, ← sq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_norm_sq _).symm
      rw [hfrob, hsq] at hcs
      have hsum_nonneg : 0 ≤ ∑ i : α, ∑ j : α, ‖B i j‖ * (‖xS i‖ * ‖xS j‖) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
      have hroot : ∑ i : α, ∑ j : α, ‖B i j‖ * (‖xS i‖ * ‖xS j‖) ≤
          Real.sqrt (frobSq (toFlat B)) * vecNormSq xS := by
        have hrhs_nonneg : 0 ≤ Real.sqrt (frobSq (toFlat B)) * vecNormSq xS :=
          mul_nonneg (Real.sqrt_nonneg _) (vecNormSq_nonneg _)
        have hsq_le : (∑ i : α, ∑ j : α, ‖B i j‖ * (‖xS i‖ * ‖xS j‖)) ^ 2 ≤
            (Real.sqrt (frobSq (toFlat B)) * vecNormSq xS) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (frobSq_nonneg _)]
          exact hcs
        nlinarith
      have hM_ge : Real.sqrt (frobSq (toFlat B)) ≤ M := by dsimp [M]; linarith
      exact hre_le.trans (hroot.trans (mul_le_mul_of_nonneg_right hM_ge (vecNormSq_nonneg xS)))
    have hA_lower : μ * vecNormSq yS ≤ (star x ⬝ᵥ A.mulVec x).re := by
      have hA_diag : (star x ⬝ᵥ A.mulVec x).re = ∑ i : α, e i * Complex.normSq (y i) := by
        have hval : star x ⬝ᵥ A.mulVec x =
            star y ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ e)).mulVec y := by
          rw [hspec_eq]
          have hstep1 : (U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ).mulVec x =
              U.mulVec ((Matrix.diagonal (RCLike.ofReal ∘ e)).mulVec y) := by
            dsimp [y]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rw [hstep1]
          have hadj : ∀ z : α → ℂ, star x ⬝ᵥ U.mulVec z = star y ⬝ᵥ z := fun z => by
            dsimp [y]
            simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
              Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          exact hadj _
        rw [hval]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (star (y i) * ((e i : ℂ) * y i)).re = e i * Complex.normSq (y i)
        simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
        ring
      rw [hA_diag, vecNormSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [yS, hi, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (Finset.inf'_le e hi) (Complex.normSq_nonneg _)
      · simp only [yS, hi, ↓reduceIte, map_zero, mul_zero]
        exact mul_nonneg (he_nonneg i) (Complex.normSq_nonneg _)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hB_eq]
    have hre : 0 ≤ (star x ⬝ᵥ A.mulVec x - ((μ / M : ℝ) : ℂ) * (star xS ⬝ᵥ B.mulVec xS)).re := by
      rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hdiv : (μ / M) * (star xS ⬝ᵥ B.mulVec xS).re ≤ μ * vecNormSq yS := by
        calc (μ / M) * (star xS ⬝ᵥ B.mulVec xS).re
            ≤ (μ / M) * (M * vecNormSq yS) :=
              mul_le_mul_of_nonneg_left hB_bound (div_nonneg (le_of_lt hμ_pos) (le_of_lt hM_pos))
          _ = μ * vecNormSq yS := by field_simp [ne_of_gt hM_pos]
      linarith
    have him : (star x ⬝ᵥ A.mulVec x - ((μ / M : ℝ) : ℂ) * (star xS ⬝ᵥ B.mulVec xS)).im = 0 := by
      have h1 : (star x ⬝ᵥ A.mulVec x).im = 0 := (Complex.nonneg_iff.mp (hAquad x)).2.symm
      have h2 : (star xS ⬝ᵥ B.mulVec xS).im = 0 := (Complex.nonneg_iff.mp (hBquad xS)).2.symm
      rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h1, h2]
      ring
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-! ### Part 1: Rank-nullity existence of a nonzero `SR ≤ 2` vector in `range(τ)` and full-PT-rank descent -/

/-- For any `2 ⊗ 4` operator `τ` with `¬ HasOperatorRankAtMost 4 τ` and any couplings
`D : Fin 2 → M_4(ℂ)`, there exists a nonzero vector `y = τ.mulVec v` in `range(τ)` whose
Schur-graph image has Schmidt rank at most `2` (in fact `(D 0)ᴴ y_0 + (D 1)ᴴ y_1 = 0`). -/
theorem exists_nonzero_range_schurGraph_sr_le_two
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hr4 : ¬ HasOperatorRankAtMost 4 τ) :
    ∃ v : Fin 2 × Fin 4 → ℂ,
      τ.mulVec v ≠ 0 ∧
      HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (τ.mulVec v)) := by
  let L : (Fin 2 × Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun y => (D 0)ᴴ.mulVec (fun b => y (0, b)) + (D 1)ᴴ.mulVec (fun b => y (1, b))
      map_add' := fun x y => by
        ext b
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x => by
        ext b
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.add_apply, Matrix.mulVec,
          dotProduct, mul_left_comm, ← Finset.mul_sum]
        ring }
  by_contra hno
  push Not at hno
  have hinj : Function.Injective (L.comp (LinearMap.range (Matrix.toLin' τ)).subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨y, ⟨v, rfl⟩⟩ hy
    ext p
    have hLy : L (τ.mulVec v) = 0 := hy
    by_contra hne
    have hτv_ne : τ.mulVec v ≠ 0 := fun h0 => hne (by simp [h0])
    have hsr : HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (τ.mulVec v)) := by
      let y0 : Fin 4 → ℂ := fun b => τ.mulVec v (0, b)
      let y1 : Fin 4 → ℂ := fun b => τ.mulVec v (1, b)
      have hG : (schurGraphMatrix D).mulVec (τ.mulVec v) =
          vecTensor (![1, 0, 0] : Fin 3 → ℂ) y0 + vecTensor (![0, 1, 0] : Fin 3 → ℂ) y1 := by
        ext ⟨a, b⟩
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
        fin_cases a
        · simp only [schurGraphMatrix, Matrix.of_apply, Pi.add_apply, vecTensor_apply]
          change (∑ x : Fin 4, (if (0 : Fin 2) = 0 ∧ b = x then (1 : ℂ) else 0) * τ.mulVec v (0, x)) +
              (∑ x : Fin 4, (if (0 : Fin 2) = 1 ∧ b = x then (1 : ℂ) else 0) * τ.mulVec v (1, x)) =
            1 * y0 b + 0 * y1 b
          rw [Finset.sum_eq_single b]
          · simp [y0]
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ b) h
        · simp only [schurGraphMatrix, Matrix.of_apply, Pi.add_apply, vecTensor_apply]
          change (∑ x : Fin 4, (if (1 : Fin 2) = 0 ∧ b = x then (1 : ℂ) else 0) * τ.mulVec v (0, x)) +
              (∑ x : Fin 4, (if (1 : Fin 2) = 1 ∧ b = x then (1 : ℂ) else 0) * τ.mulVec v (1, x)) =
            0 * y0 b + 1 * y1 b
          have h0 : (∑ x : Fin 4, (if (1 : Fin 2) = 0 ∧ b = x then (1 : ℂ) else 0) * τ.mulVec v (0, x)) = 0 := by
            simp
          rw [h0, zero_add, Finset.sum_eq_single b]
          · simp [y1]
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ b) h
        · have hb := congrFun hLy b
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.zero_apply] at hb
          change (∑ x : Fin 4, -(D 0)ᴴ b x * (τ.mulVec v) (0, x)) +
              (∑ x : Fin 4, -(D 1)ᴴ b x * (τ.mulVec v) (1, x)) = 0 * y0 b + 0 * y1 b
          simp only [neg_mul, Finset.sum_neg_distrib, zero_mul, add_zero]
          have hb' : (∑ x : Fin 4, (D 0)ᴴ b x * (τ.mulVec v) (0, x)) +
              (∑ x : Fin 4, (D 1)ᴴ b x * (τ.mulVec v) (1, x)) = 0 := hb
          linear_combination -hb'
      rw [hG]
      exact hasSchmidtRankAtMost_add
        (hasSchmidtRankAtMost_vecTensor _ y0)
        (hasSchmidtRankAtMost_vecTensor _ y1)
    exact hno v hτv_ne hsr
  have hle : Module.finrank ℂ (LinearMap.range (Matrix.toLin' τ)) ≤ 4 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using h1
  apply hr4
  let R := LinearMap.range (Matrix.toLin' τ)
  let B := Module.finBasis ℂ R
  let k := Module.finrank ℂ R
  have hk : k ≤ 4 := hle
  let u : Fin 4 → Fin 2 × Fin 4 → ℂ := fun j =>
    if h : j.val < k then (B ⟨j.val, h⟩ : Fin 2 × Fin 4 → ℂ) else 0
  let w : Fin 4 → Fin 2 × Fin 4 → ℂ := fun j p =>
    if h : j.val < k then
      star (B.repr ⟨τ.mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩ ⟨j.val, h⟩)
    else 0
  refine ⟨u, w, fun i p => ?_⟩
  have hcol : τ.mulVec (Pi.single p 1) =
      ∑ j : Fin k, B.repr ⟨τ.mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩ j • (B j : Fin 2 × Fin 4 → ℂ) := by
    have hsum := B.sum_repr ⟨τ.mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩
    have hval := congrArg Subtype.val hsum.symm
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hval
  have hcol_i := congrFun hcol i
  have hτ_ip : τ i p = τ.mulVec (Pi.single p 1) i := by
    simp [Matrix.mulVec_single]
  rw [hτ_ip, hcol_i]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum4 : (∑ j : Fin 4, u j i * star (w j p)) =
      ∑ j : Fin k, (B j : Fin 2 × Fin 4 → ℂ) i *
        B.repr ⟨τ.mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩ j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 4 => j.val < k)]
    have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin 4 => ¬ j.val < k), u j i * star (w j p)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hnot : ¬ j.val < k := (Finset.mem_filter.mp hj).2
      simp [u, hnot]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun m _ => ⟨⟨m.val, lt_of_lt_of_le m.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, rfl⟩)
      (fun j hj => ?_)
    have hlt : j.val < k := (Finset.mem_filter.mp hj).2
    simp [u, w, hlt]
  rw [hsum4]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Full-PT-Rank Rank-1 Descent Theorem**:
for every `2 ⊗ 4` PPT operator `τ` with `¬ HasOperatorRankAtMost 4 τ` whose partial transpose
`partialTransposeB τ` has trivial kernel (covering all biranks `(5, 8)`, `(6, 8)`, `(7, 8)`,
`(8, 8)`), and every `D : Fin 2 → M_4(ℂ)`, there exists a nonzero rank-1 operator
`σ = ε • pureProj y` satisfying `InSchmidtCone 2 (schurGraphDilate D σ)` and `IsPPT (τ - σ)`. -/
theorem exists_schurGraphDilate_rankOne_ppt_descent_of_pt_posDef
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hPPT : IsPPT τ) (hr4 : ¬ HasOperatorRankAtMost 4 τ)
    (hpt_ker : ∀ x : Fin 2 × Fin 4 → ℂ, (partialTransposeB τ).mulVec x = 0 → x = 0) :
    ∃ σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT (τ - σ) := by
  obtain ⟨v, hτv_ne, hsr⟩ := exists_nonzero_range_schurGraph_sr_le_two D hr4
  let y : Fin 2 × Fin 4 → ℂ := τ.mulVec v
  have hP_psd : (pureProj y).PosSemidef := pureProj_posSemidef y
  have hker_sub : ∀ x : Fin 2 × Fin 4 → ℂ, τ.mulVec x = 0 → (pureProj y).mulVec x = 0 := by
    intro x hx
    rw [pureProj_mulVec]
    have hdot : star y ⬝ᵥ x = 0 := by
      dsimp [y]
      have h1 : star (τ.mulVec v) ⬝ᵥ x = star v ⬝ᵥ τ.mulVec x := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
          star_sum, star_mul']
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hji : star (τ j i) = τ i j := by
          have := congr_fun (congr_fun hPPT.1.isHermitian.eq i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hji]; ring
      rw [h1, hx, dotProduct_zero]
    rw [hdot, zero_smul]
  obtain ⟨ε₁, hε₁, hsub₁⟩ := exists_pos_smul_sub_posSemidef_of_ker_subset hPPT.1 hP_psd hker_sub
  obtain ⟨ε₂, hε₂, hsub₂⟩ :=
    exists_pos_smul_sub_posSemidef_of_ker_negDef hPPT.2
      (partialTransposeB_isHermitian hP_psd.isHermitian)
      (fun x hx hker => absurd (hpt_ker x hker) hx)
  let ε : ℝ := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁ hε₂
  let σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := (ε : ℂ) • pureProj y
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro hσ0
    have hp0 : pureProj y = 0 := by
      have hne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε_pos)
      exact (smul_eq_zero.mp hσ0).resolve_left hne
    have hmul := congrArg (fun M => M.mulVec y) hp0
    rw [Matrix.zero_mulVec, pureProj_mulVec] at hmul
    have hnorm : star y ⬝ᵥ y ≠ 0 := by
      intro h0
      have hre : vecNormSq y = 0 := by
        rw [← star_dotProduct_self_re y, h0, Complex.zero_re]
      exact hτv_ne ((vecNormSq_eq_zero_iff y).mp hre)
    exact hτv_ne ((smul_eq_zero.mp hmul).resolve_left hnorm)
  · have hdil : schurGraphDilate D σ = pureProj ((Real.sqrt ε : ℂ) • (schurGraphMatrix D).mulVec y) := by
      ext p q
      simp only [schurGraphDilate, σ, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
        pureProj, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hG : (schurGraphMatrix D * pureProj y * (schurGraphMatrix D)ᴴ) p q =
          (schurGraphMatrix D).mulVec y p * (starRingEnd ℂ) ((schurGraphMatrix D).mulVec y q) := by
        simp only [Matrix.mul_apply, pureProj, Matrix.mulVec, dotProduct,
          Matrix.conjTranspose_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
          Complex.star_def]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hG]
      have hsq : (Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ) = (ε : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hε_pos)]
      calc (ε : ℂ) * ((schurGraphMatrix D).mulVec y p * (starRingEnd ℂ) ((schurGraphMatrix D).mulVec y q))
          = ((Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ)) *
              ((schurGraphMatrix D).mulVec y p * (starRingEnd ℂ) ((schurGraphMatrix D).mulVec y q)) := by
            rw [hsq]
        _ = (Real.sqrt ε : ℂ) * (schurGraphMatrix D).mulVec y p *
              ((Real.sqrt ε : ℂ) * (starRingEnd ℂ) ((schurGraphMatrix D).mulVec y q)) := by ring
    rw [hdil]
    exact inSchmidtCone_pureProj (hasSchmidtRankAtMost_smul _ hsr)
  · refine ⟨?_, ?_⟩
    · have hle : ε ≤ ε₁ := min_le_left _ _
      have hsplit : τ - σ = (τ - (ε₁ : ℂ) • pureProj y) + ((ε₁ - ε : ℝ) : ℂ) • pureProj y := by
        ext i j; simp [σ]; ring
      rw [hsplit]
      have hnonneg : (0 : ℂ) ≤ ((ε₁ - ε : ℝ) : ℂ) :=
        Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr hle], by simp⟩
      exact hsub₁.add (hP_psd.smul hnonneg)
    · have hle : ε ≤ ε₂ := min_le_right _ _
      rw [partialTransposeB_sub, partialTransposeB_smul]
      have hsplit : partialTransposeB τ - (ε : ℂ) • partialTransposeB (pureProj y) =
          (((ε / ε₂ : ℝ) : ℂ) • (partialTransposeB τ - (ε₂ : ℂ) • partialTransposeB (pureProj y))) +
          (((1 - ε / ε₂ : ℝ) : ℂ) • partialTransposeB τ) := by
        ext i j
        have hne : (ε₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε₂)
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
        field_simp [hne]
        ring
      rw [hsplit]
      have hdiv_nonneg : 0 ≤ ε / ε₂ := div_nonneg (le_of_lt hε_pos) (le_of_lt hε₂)
      have hdiv_le_one : ε / ε₂ ≤ 1 := (div_le_one hε₂).mpr hle
      have h1 : (0 : ℂ) ≤ ((ε / ε₂ : ℝ) : ℂ) :=
        Complex.nonneg_iff.mpr ⟨by simp [hdiv_nonneg], by simp⟩
      have h2 : (0 : ℂ) ≤ ((1 - ε / ε₂ : ℝ) : ℂ) :=
        Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr hdiv_le_one], by simp⟩
      exact (hsub₂.smul h1).add (hPPT.2.smul h2)

/-! ### Part 2: Hahn–Banach Kernel-PT Separation Theorem and Master Reduction of Question 3.9 -/

/-- Entrywise bound `‖σ i j‖ ≤ σ.trace.re` for any PSD matrix `σ` (used for compactness of the
trace-1 slice). -/
theorem norm_entry_le_trace_re_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : σ.PosSemidef) (i j : α) :
    ‖σ i j‖ ≤ σ.trace.re := by
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ).2
  have hdiag_nonneg : ∀ k : α, 0 ≤ (σ k k).re := fun k => by
    have hk := (Complex.nonneg_iff.mp (hquad (Pi.single k 1))).1
    simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using hk
  have hdiag_le : ∀ k : α, (σ k k).re ≤ σ.trace.re := fun k => by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.single_le_sum (fun m _ => hdiag_nonneg m) (Finset.mem_univ k)
  -- By 2x2 PSD principal minor: `‖σ i j‖² ≤ (σ i i).re * (σ j j).re`.
  by_cases h0 : σ i j = 0
  · rw [h0, norm_zero]
    exact (hdiag_nonneg i).trans (hdiag_le i)
  · let u : ℂ := star (σ i j) / (‖σ i j‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
    have hu_mul : u * σ i j = (‖σ i j‖ : ℂ) := by
      dsimp [u]
      have hne : (‖σ i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hsq : star (σ i j) * σ i j = (‖σ i j‖ : ℂ) * (‖σ i j‖ : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', sq]
      calc (star (σ i j) / (‖σ i j‖ : ℂ)) * σ i j
          = (star (σ i j) * σ i j) / (‖σ i j‖ : ℂ) := by ring
        _ = ((‖σ i j‖ : ℂ) * (‖σ i j‖ : ℂ)) / (‖σ i j‖ : ℂ) := by rw [hsq]
        _ = (‖σ i j‖ : ℂ) := by field_simp [hne]
    -- Evaluate `0 ≤ ⟨e_i - u e_j, σ (e_i - u e_j)⟩.re` if `i ≠ j` (and directly if `i = j`).
    by_cases hij : i = j
    · subst hij
      have him : (σ i i).im = 0 := by
        have hk := (Complex.nonneg_iff.mp (hquad (Pi.single i 1))).2
        simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using hk.symm
      have hnorm_eq : ‖σ i i‖ = (σ i i).re := by
        have h1 : σ i i = ((σ i i).re : ℂ) := Complex.ext (Complex.ofReal_re _).symm (by simp [him])
        conv_lhs => rw [h1]
        rw [Complex.norm_real, Real.norm_of_nonneg (hdiag_nonneg i)]
      rw [hnorm_eq]
      exact hdiag_le i
    · let v : α → ℂ := Pi.single i (1 : ℂ) - u • Pi.single j (1 : ℂ)
      have hv_nonneg : 0 ≤ (star v ⬝ᵥ σ.mulVec v).re := (Complex.nonneg_iff.mp (hquad v)).1
      have hσji : σ j i = star (σ i j) := by
        have := congr_fun (congr_fun hσ.isHermitian.eq j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hv_calc : (star v ⬝ᵥ σ.mulVec v).re = (σ i i).re + (σ j j).re - 2 * ‖σ i j‖ := by
        have h1 : star v ⬝ᵥ σ.mulVec v =
            σ i i - u * σ i j - star u * σ j i + (star u * u) * σ j j := by
          have hmv : σ.mulVec v = fun k => σ k i - u * σ k j := by
            ext k
            simp only [v, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
          rw [hmv]
          have hst : star v = fun k => (if k = i then (1 : ℂ) else 0) -
              (if k = j then star u else 0) := by
            ext k; simp only [v, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_apply, star_sub, Complex.star_def, apply_ite (starRingEnd ℂ),
              map_one, map_zero, mul_ite, mul_one, mul_zero]
          rw [hst]
          simp only [dotProduct, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, zero_mul,
            one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        rw [h1, hσji, hu_mul]
        have hsu : star u * star (σ i j) = (‖σ i j‖ : ℂ) := by
          have hst := congrArg star hu_mul
          simpa [star_mul', Complex.star_def] using hst
        have huu : star u * u = 1 := by
          rw [Complex.star_def, Complex.conj_mul', hu_norm]; simp
        rw [hsu, huu, one_mul]
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
        ring
      rw [hv_calc] at hv_nonneg
      have hsum_le : (σ i i).re + (σ j j).re ≤ σ.trace.re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
        have hsub : ({i, j} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hdiag_nonneg k)
        rwa [Finset.sum_pair hij] at hle
      have hnorm_nn : 0 ≤ ‖σ i j‖ := norm_nonneg _
      linarith

/-- Partial transpose `partialTransposeB` is self-adjoint under the Hilbert–Schmidt trace pairing. -/
theorem trace_mul_partialTransposeB {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix (m × n) (m × n) ℂ) :
    (A * partialTransposeB B).trace = (partialTransposeB A * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTransposeB]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext a; arg 2; ext b; rw [Fintype.sum_prod_type]
  conv_rhs =>
    arg 2; ext a; arg 2; ext b; rw [Fintype.sum_prod_type]
  -- Swap `b` and `b'` in the 4-fold sum.
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma isHermitian_projConj {α : Type*} [Fintype α] [DecidableEq α]
    {P A : Matrix α α ℂ} (hP : P.IsHermitian) (hA : A.IsHermitian) :
    (P * A * P).IsHermitian := by
  change (P * A * P)ᴴ = P * A * P
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, hA.eq, Matrix.mul_assoc]

private lemma mul_projConj_mul {α : Type*} [Fintype α] [DecidableEq α]
    {P A : Matrix α α ℂ} (hP : P * P = P) :
    P * (P * A * P) * P = P * A * P := by
  calc P * (P * A * P) * P = (P * P) * A * (P * P) := by simp only [Matrix.mul_assoc]
    _ = P * A * P := by rw [hP]

private lemma mul_neg_smul_idem {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℂ} (hP : P * P = P) (c : ℂ) :
    P * (-(c • P)) * P = -(c • P) := by
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hP, hP]

private lemma frobSq_real_smul {α : Type*} [Fintype α] (r : ℝ) (A : Matrix α α ℂ) :
    frobSq (toFlat ((r : ℂ) • A)) = r ^ 2 * frobSq (toFlat A) := by
  unfold frobSq toFlat
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← sq, Finset.mul_sum]

set_option maxHeartbeats 800000 in
/-- **Hahn–Banach Kernel-PT Separation Theorem for `2 ⊗ 4` Schur-Graph Dilations**:
for any `2 ⊗ 4` PPT operator `τ` with `¬ HasOperatorRankAtMost 4 τ` and any `D : Fin 2 → M_4(ℂ)`,
if every nonzero PSD `Q₀` supported in `ker(partialTransposeB τ)` (i.e. `Q₀ * partialTransposeB τ = 0`)
admits a vector `y = τ.mulVec v ∈ range(τ)` with `HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec y)`
and `(star y ⬝ᵥ (partialTransposeB Q₀).mulVec y).re < 0`, then there exists a nonzero `σ` with
`InSchmidtCone 2 (schurGraphDilate D σ)` and `IsPPT (τ - σ)`. -/
theorem exists_ppt_descent_of_forall_ker_pt_witness_neg
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hPPT : IsPPT τ) (hr4 : ¬ HasOperatorRankAtMost 4 τ)
    (hker_pt : ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * partialTransposeB τ = 0 →
      ∃ v : Fin 2 × Fin 4 → ℂ,
        HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (τ.mulVec v)) ∧
        (star (τ.mulVec v) ⬝ᵥ (partialTransposeB Q₀).mulVec (τ.mulVec v)).re < 0) :
    ∃ σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT (τ - σ) := by
  classical
  -- Step 1: If `partialTransposeB τ` has trivial kernel, apply full-PT-rank rank-1 descent directly.
  by_cases hpt_ker : ∀ x : Fin 2 × Fin 4 → ℂ, (partialTransposeB τ).mulVec x = 0 → x = 0
  · exact exists_schurGraphDilate_rankOne_ppt_descent_of_pt_posDef D hPPT hr4 hpt_ker
  -- Step 2: Otherwise `ker(partialTransposeB τ) ≠ 0`; build its orthogonal projection `P_K`.
  push Not at hpt_ker
  obtain ⟨x_ker, hx_ker_mul, hx_ker_ne⟩ := hpt_ker
  let U : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    (hPPT.2.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let e : Fin 2 × Fin 4 → ℝ := hPPT.2.isHermitian.eigenvalues
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hPPT.2.isHermitian.eigenvectorUnitary.2
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hPPT.2.isHermitian.eigenvectorUnitary.2
  have hspec_pt : partialTransposeB τ = U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := by
    have h := hPPT.2.isHermitian.spectral_theorem
    simpa [U, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let dK : Fin 2 × Fin 4 → ℂ := fun i => if e i = 0 then 1 else 0
  let P_K : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := U * Matrix.diagonal dK * Uᴴ
  have hPK_herm : P_K.IsHermitian := by
    change (U * Matrix.diagonal dK * Uᴴ)ᴴ = U * Matrix.diagonal dK * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    simp only [Matrix.diagonal_apply, Pi.star_apply, dK]
    split_ifs <;> simp
  have hPK_idem : P_K * P_K = P_K := by
    dsimp [P_K]
    calc U * Matrix.diagonal dK * Uᴴ * (U * Matrix.diagonal dK * Uᴴ)
        = U * Matrix.diagonal dK * (Uᴴ * U) * Matrix.diagonal dK * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dK * Matrix.diagonal dK) * Uᴴ := by
          rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal dK * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i; dsimp [dK]; split_ifs <;> simp
  have hPK_pt : P_K * partialTransposeB τ = 0 := by
    rw [hspec_pt]
    dsimp [P_K]
    calc U * Matrix.diagonal dK * Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ)
        = U * (Matrix.diagonal dK * Matrix.diagonal (RCLike.ofReal ∘ e)) * Uᴴ := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul]
      _ = U * 0 * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          simp only [Matrix.diagonal_apply, Matrix.zero_apply, Function.comp_apply, dK]
          split_ifs <;> simp_all
      _ = 0 := by simp
  have hPK_mul_eq_self : ∀ x : Fin 2 × Fin 4 → ℂ,
      (partialTransposeB τ).mulVec x = 0 → P_K.mulVec x = x := by
    intro x hx
    let y : Fin 2 × Fin 4 → ℂ := Uᴴ.mulVec x
    have hdiag_y : (Matrix.diagonal (RCLike.ofReal ∘ e)).mulVec y = 0 := by
      have h1 : U.mulVec ((Matrix.diagonal (RCLike.ofReal ∘ e)).mulVec y) = 0 := by
        dsimp [y]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        change (U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ).mulVec x = 0
        rw [← hspec_pt, hx]
      have h2 := congrArg (fun z => Uᴴ.mulVec z) h1
      rwa [Matrix.mulVec_mulVec, hUhU, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    have hdK_y : (Matrix.diagonal dK).mulVec y = y := by
      ext i
      rw [Matrix.mulVec_diagonal]
      by_cases hi : e i = 0
      · simp [dK, hi]
      · have hyi : (e i : ℂ) * y i = 0 := by
          have := congrFun hdiag_y i
          simpa [Matrix.mulVec_diagonal] using this
        have hy0 : y i = 0 := (mul_eq_zero.mp hyi).resolve_left (Complex.ofReal_ne_zero.mpr hi)
        simp [dK, hi, hy0]
    dsimp [P_K]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change U.mulVec ((Matrix.diagonal dK).mulVec y) = x
    rw [hdK_y]
    dsimp [y]
    rw [Matrix.mulVec_mulVec, hUUh, Matrix.one_mulVec]
  -- Step 3: Define the compact convex trace-1 slice `S_norm` and closed convex set `M`.
  let S_norm : Set (Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :=
    {σ | InSchmidtCone 2 (schurGraphDilate D σ) ∧
         (∀ v : Fin 2 × Fin 4 → ℂ, τ.mulVec v = 0 → σ.mulVec v = 0) ∧
         σ.trace.re = 1}
  -- `S_norm` is nonempty via `exists_nonzero_range_schurGraph_sr_le_two`.
  have hS_ne : S_norm.Nonempty := by
    obtain ⟨v₀, hv₀_ne, hv₀_sr⟩ := exists_nonzero_range_schurGraph_sr_le_two D hr4
    let y₀ := τ.mulVec v₀
    have hy₀_pos : 0 < vecNormSq y₀ :=
      lt_of_le_of_ne (vecNormSq_nonneg y₀) fun h => hv₀_ne ((vecNormSq_eq_zero_iff y₀).mp h.symm)
    let c : ℝ := (vecNormSq y₀)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hy₀_pos
    let σ₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := (c : ℂ) • pureProj y₀
    refine ⟨σ₀, ?_, ?_, ?_⟩
    · have hdil : schurGraphDilate D σ₀ =
          pureProj ((Real.sqrt c : ℂ) • (schurGraphMatrix D).mulVec y₀) := by
        ext p q
        simp only [schurGraphDilate, σ₀, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
          pureProj, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hG : (schurGraphMatrix D * pureProj y₀ * (schurGraphMatrix D)ᴴ) p q =
            (schurGraphMatrix D).mulVec y₀ p * (starRingEnd ℂ) ((schurGraphMatrix D).mulVec y₀ q) := by
          simp only [Matrix.mul_apply, pureProj, Matrix.mulVec, dotProduct,
            Matrix.conjTranspose_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
            Complex.star_def]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hG]
        have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hc_pos)]
        calc (c : ℂ) * ((schurGraphMatrix D).mulVec y₀ p * (starRingEnd ℂ) ((schurGraphMatrix D).mulVec y₀ q))
            = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) *
                ((schurGraphMatrix D).mulVec y₀ p * (starRingEnd ℂ) ((schurGraphMatrix D).mulVec y₀ q)) := by
              rw [hsq]
          _ = (Real.sqrt c : ℂ) * (schurGraphMatrix D).mulVec y₀ p *
                ((Real.sqrt c : ℂ) * (starRingEnd ℂ) ((schurGraphMatrix D).mulVec y₀ q)) := by ring
      rw [hdil]
      exact inSchmidtCone_pureProj (hasSchmidtRankAtMost_smul _ hv₀_sr)
    · intro x hx
      dsimp [σ₀]
      rw [Matrix.smul_mulVec, pureProj_mulVec]
      have hdot : star y₀ ⬝ᵥ x = 0 := by
        dsimp [y₀]
        have h1 : star (τ.mulVec v₀) ⬝ᵥ x = star v₀ ⬝ᵥ τ.mulVec x := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
            star_sum, star_mul']
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hji : star (τ j i) = τ i j := by
            have := congr_fun (congr_fun hPPT.1.isHermitian.eq i) j
            simpa [Matrix.conjTranspose_apply] using this
          rw [hji]; ring
        rw [h1, hx, dotProduct_zero]
      rw [hdot, zero_smul, smul_zero]
    · have htr : (pureProj y₀).trace.re = vecNormSq y₀ := by
        have h1 : (pureProj y₀).trace = star y₀ ⬝ᵥ y₀ := by
          simpa [Matrix.one_mul] using trace_mul_pureProj (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) y₀
        rw [h1, star_dotProduct_self_re]
      dsimp [σ₀]
      rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, htr]
      exact inv_mul_cancel₀ (ne_of_gt hy₀_pos)
  -- `toFlat '' S_norm` is compact!
  have hS_compact : IsCompact (toFlat '' S_norm) := by
    have hcont_dil : Continuous fun f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ =>
        toFlat (schurGraphDilate D (ofFlat f)) := by
      refine continuous_pi fun ⟨p, q⟩ => ?_
      simp only [toFlat, schurGraphDilate, ofFlat, Matrix.mul_apply, Matrix.of_apply]
      refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
      exact continuous_finsetSum _ fun k _ => Continuous.mul continuous_const (continuous_apply (k, j))
    have hclosed_cone : IsClosed {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ |
        InSchmidtCone 2 (schurGraphDilate D (ofFlat f))} := by
      have heq : {f | InSchmidtCone 2 (schurGraphDilate D (ofFlat f))} =
          (fun f => toFlat (schurGraphDilate D (ofFlat f))) ⁻¹'
            (toFlat '' {M : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ | InSchmidtCone 2 M}) := by
        ext f; constructor
        · intro hf; exact ⟨schurGraphDilate D (ofFlat f), hf, rfl⟩
        · rintro ⟨M, hM, hEq⟩
          change InSchmidtCone 2 (schurGraphDilate D (ofFlat f))
          rw [← toFlat_injective hEq]; exact hM
      rw [heq]
      exact (isClosed_inSchmidtConeFlat 2).preimage hcont_dil
    have hclosed_ker : IsClosed {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ |
        ∀ v : Fin 2 × Fin 4 → ℂ, τ.mulVec v = 0 → (ofFlat f).mulVec v = 0} := by
      have heq : {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ |
          ∀ v, τ.mulVec v = 0 → (ofFlat f).mulVec v = 0} =
          ⋂ (v : Fin 2 × Fin 4 → ℂ) (_ : τ.mulVec v = 0),
            {f | (ofFlat f).mulVec v = 0} := by
        ext f; simp
      rw [heq]
      refine isClosed_iInter fun v => isClosed_iInter fun _ => ?_
      have hcont_mv : Continuous fun f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ =>
          (ofFlat f).mulVec v := by
        refine continuous_pi fun i => ?_
        simp only [Matrix.mulVec, dotProduct, ofFlat, Matrix.of_apply]
        exact continuous_finsetSum _ fun j _ => (continuous_apply (i, j)).mul continuous_const
      exact isClosed_eq hcont_mv continuous_const
    have hclosed_tr : IsClosed {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ |
        (ofFlat f).trace.re = 1} := by
      have hcont_tr : Continuous fun f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ =>
          (ofFlat f).trace.re := by
        have : (fun f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ => (ofFlat f).trace.re) =
            fun f => ∑ i : Fin 2 × Fin 4, (f (i, i)).re := by
          ext f; simp [Matrix.trace, Matrix.diag, ofFlat, Complex.re_sum]
        rw [this]
        exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (continuous_apply (i, i))
      exact isClosed_eq hcont_tr continuous_const
    have heq_S : toFlat '' S_norm =
        {f | InSchmidtCone 2 (schurGraphDilate D (ofFlat f))} ∩
        {f | ∀ v, τ.mulVec v = 0 → (ofFlat f).mulVec v = 0} ∩
        {f | (ofFlat f).trace.re = 1} := by
      ext f
      constructor
      · rintro ⟨σ, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨⟨by simpa using h1, by simpa using h2⟩, by simpa using h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨ofFlat f, ⟨h1, h2, h3⟩, toFlat_ofFlat f⟩
    have hclosed_S : IsClosed (toFlat '' S_norm) := by
      rw [heq_S]; exact (hclosed_cone.inter hclosed_ker).inter hclosed_tr
    have hsub_ball : toFlat '' S_norm ⊆ Metric.closedBall 0 1 := by
      rintro _ ⟨σ, ⟨hcone, _, htr⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro ⟨i, j⟩
      have hσ_psd : σ.PosSemidef :=
        posSemidef_of_schurGraphDilate_posSemidef D (inSchmidtCone_posSemidef hcone)
      simpa [toFlat, htr] using norm_entry_le_trace_re_of_posSemidef hσ_psd i j
    exact (isCompact_closedBall 0 1).of_isClosed_subset hclosed_S hsub_ball
  -- Step 4: Define `projPT σ := P_K * partialTransposeB σ * P_K`, `Pos_K`, and `M = projPT(S_norm) + Pos_K`.
  let projPT : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ →
      Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    fun σ => P_K * partialTransposeB σ * P_K
  let Pos_K : Set (Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :=
    {R | R.PosSemidef ∧ P_K * R * P_K = R}
  let M : Set (Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :=
    {Z | ∃ σ ∈ S_norm, ∃ R ∈ Pos_K, Z = projPT σ + R}
  have hcont_proj : Continuous fun f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ =>
      toFlat (projPT (ofFlat f)) := by
    refine continuous_pi fun ⟨i, j⟩ => ?_
    simp only [toFlat, projPT, ofFlat, Matrix.mul_apply, partialTransposeB, Matrix.of_apply]
    refine continuous_finsetSum _ fun k _ => Continuous.mul ?_ continuous_const
    exact continuous_finsetSum _ fun l _ =>
      Continuous.mul continuous_const (continuous_apply ((l.1, k.2), (k.1, l.2)))
  have hPosK_closed : IsClosed (toFlat '' Pos_K) := by
    have heq : toFlat '' Pos_K =
        {f | (ofFlat f).PosSemidef} ∩ {f | P_K * ofFlat f * P_K = ofFlat f} := by
      ext f; constructor
      · rintro ⟨R, ⟨h1, h2⟩, rfl⟩; exact ⟨by simpa using h1, by simpa using h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨ofFlat f, ⟨h1, h2⟩, toFlat_ofFlat f⟩
    rw [heq]
    have h1 : IsClosed {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ | (ofFlat f).PosSemidef} := by
      have heq_psd : {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ | (ofFlat f).PosSemidef} =
          {f | (ofFlat f).IsHermitian} ∩
            ⋂ x : Fin 2 × Fin 4 → ℂ, {f | 0 ≤ (star x ⬝ᵥ (ofFlat f).mulVec x).re} := by
        ext f
        rw [Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · rintro ⟨hH, hq⟩
          exact ⟨hH, fun x => (Complex.nonneg_iff.mp (hq x)).1⟩
        · rintro ⟨hH, hq⟩
          exact ⟨hH, fun x => Complex.nonneg_iff.mpr
            ⟨hq x, (star_dotProduct_mulVec_im_eq_zero_of_isHermitian hH x).symm⟩⟩
      rw [heq_psd]
      have hH_cl : IsClosed {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ | (ofFlat f).IsHermitian} := by
        have : {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ | (ofFlat f).IsHermitian} =
            ⋂ p : (Fin 2 × Fin 4) × (Fin 2 × Fin 4), {f | star (f (p.2, p.1)) = f p} := by
          ext f
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian, ofFlat]
          constructor
          · intro h ⟨i, j⟩
            have := congr_fun (congr_fun h i) j
            simpa [Matrix.conjTranspose_apply] using this
          · intro h
            ext i j
            simpa [Matrix.conjTranspose_apply] using h (i, j)
        rw [this]
        exact isClosed_iInter fun p =>
          isClosed_eq (Complex.continuous_conj.comp (continuous_apply (p.2, p.1))) (continuous_apply p)
      have hq_cl : IsClosed (⋂ x : Fin 2 × Fin 4 → ℂ,
          {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ | 0 ≤ (star x ⬝ᵥ (ofFlat f).mulVec x).re}) := by
        refine isClosed_iInter fun x => ?_
        have hcont_q : Continuous fun f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ =>
            (star x ⬝ᵥ (ofFlat f).mulVec x).re := by
          have : (fun f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ =>
              (star x ⬝ᵥ (ofFlat f).mulVec x).re) =
              fun f => ∑ i, ∑ j, (star (x i) * (f (i, j) * x j)).re := by
            ext f; simp [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, ofFlat]
          rw [this]
          exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
            Complex.continuous_re.comp
              (continuous_const.mul ((continuous_apply (i, j)).mul continuous_const))
        exact isClosed_le continuous_const hcont_q
      exact hH_cl.inter hq_cl
    have h2 : IsClosed {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ |
        P_K * ofFlat f * P_K = ofFlat f} := by
      have hcont_l : Continuous fun f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ =>
          toFlat (P_K * ofFlat f * P_K) := by
        refine continuous_pi fun ⟨i, j⟩ => ?_
        simp only [toFlat, ofFlat, Matrix.mul_apply, Matrix.of_apply]
        refine continuous_finsetSum _ fun k _ => Continuous.mul ?_ continuous_const
        exact continuous_finsetSum _ fun l _ => Continuous.mul continuous_const (continuous_apply (l, k))
      have heq2 : {f | P_K * ofFlat f * P_K = ofFlat f} =
          {f | toFlat (P_K * ofFlat f * P_K) = f} := by
        ext f; constructor
        · intro h; change toFlat (P_K * ofFlat f * P_K) = f; rw [h, toFlat_ofFlat]
        · intro h; exact toFlat_injective (by rwa [toFlat_ofFlat])
      rw [heq2]
      exact isClosed_eq hcont_l continuous_id
    exact h1.inter h2
  have hM_closed : IsClosed (toFlat '' M) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu hz
    have hdecomp : ∀ n, ∃ σ ∈ S_norm, ∃ R ∈ Pos_K, u n = toFlat (projPT σ) + toFlat R := by
      intro n
      obtain ⟨Z, ⟨σ, hσ, R, hR, rfl⟩, hEq⟩ := hu n
      exact ⟨σ, hσ, R, hR, by rw [← hEq, toFlat_add]⟩
    choose σ hσ R hR hu_eq using hdecomp
    obtain ⟨f₀, hf₀_mem, φ, _, hφ_tendsto⟩ :=
      hS_compact.tendsto_subseq (fun n => Set.mem_image_of_mem toFlat (hσ n))
    obtain ⟨σ₀, hσ₀_mem, rfl⟩ := hf₀_mem
    have hproj_tendsto : Filter.Tendsto (fun n => toFlat (projPT (σ (φ n))))
        Filter.atTop (nhds (toFlat (projPT σ₀))) := by
      have h1 := hcont_proj.continuousAt.tendsto.comp hφ_tendsto
      simpa [Function.comp_def, ofFlat_toFlat] using h1
    have hR_tendsto : Filter.Tendsto (fun n => toFlat (R (φ n)))
        Filter.atTop (nhds (z - toFlat (projPT σ₀))) := by
      have hsub : (fun n => toFlat (R (φ n))) = fun n => u (φ n) - toFlat (projPT (σ (φ n))) := by
        ext n p
        have h := congrFun (hu_eq (φ n)) p
        simp only [Pi.sub_apply, Pi.add_apply] at h ⊢
        rw [h]; ring
      rw [hsub]
      exact (hz.comp (StrictMono.tendsto_atTop ‹StrictMono φ›)).sub hproj_tendsto
    have hR_lim : z - toFlat (projPT σ₀) ∈ toFlat '' Pos_K :=
      hPosK_closed.mem_of_tendsto hR_tendsto
        (Filter.Eventually.of_forall fun n => Set.mem_image_of_mem toFlat (hR (φ n)))
    obtain ⟨R₀, hR₀_mem, hR₀_eq⟩ := hR_lim
    refine ⟨projPT σ₀ + R₀, ⟨σ₀, hσ₀_mem, R₀, hR₀_mem, rfl⟩, ?_⟩
    rw [toFlat_add, hR₀_eq, add_sub_cancel]
  -- Step 5: Either `-δ • P_K ∈ M` for some `δ = 1/(n+1)` (giving PPT descent!), or none is in `M`.
  by_cases hhit : ∃ n : ℕ, -(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • P_K) ∈ M
  · obtain ⟨n, σ, hσ_mem, R, hR_mem, hEq⟩ := hhit
    obtain ⟨hσ_cone, hσ_ker, hσ_tr⟩ := hσ_mem
    have hσ_psd : σ.PosSemidef :=
      posSemidef_of_schurGraphDilate_posSemidef D (inSchmidtCone_posSemidef hσ_cone)
    have hσ_ne : σ ≠ 0 := by
      intro h0; rw [h0, Matrix.trace_zero, Complex.zero_re] at hσ_tr; norm_num at hσ_tr
    -- Show `Re ⟨x, (partialTransposeB σ) x⟩ < 0` for all nonzero `x ∈ ker(partialTransposeB τ)`.
    have hker_neg : ∀ x : Fin 2 × Fin 4 → ℂ, x ≠ 0 →
        (partialTransposeB τ).mulVec x = 0 →
        (star x ⬝ᵥ (partialTransposeB σ).mulVec x).re < 0 := by
      intro x hx_ne hx_ker
      have hPx : P_K.mulVec x = x := hPK_mul_eq_self x hx_ker
      have hquad_eq : star x ⬝ᵥ (partialTransposeB σ).mulVec x =
          star x ⬝ᵥ (projPT σ).mulVec x := by
        dsimp [projPT]
        rw [← Matrix.mulVec_mulVec, hPx, ← Matrix.mulVec_mulVec]
        have hadj : ∀ z : Fin 2 × Fin 4 → ℂ, star x ⬝ᵥ P_K.mulVec z = star (P_K.mulVec x) ⬝ᵥ z := by
          intro z
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
            star_sum, star_mul']
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hij : star (P_K i j) = P_K j i := by
            have := congr_fun (congr_fun hPK_herm.eq j) i
            simpa [Matrix.conjTranspose_apply] using this
          rw [hij]; ring
        rw [hadj, hPx]
      have hproj_eq : projPT σ = -(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • P_K) - R := by
        have := congrArg (fun A => A - R) hEq
        simpa using this.symm
      rw [hquad_eq, hproj_eq, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, hPx,
        dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul, Complex.sub_re,
        Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        star_dotProduct_self_re]
      have hx_pos : 0 < vecNormSq x :=
        lt_of_le_of_ne (vecNormSq_nonneg x) fun h => hx_ne ((vecNormSq_eq_zero_iff x).mp h.symm)
      have hR_nonneg : 0 ≤ (star x ⬝ᵥ R.mulVec x).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hR_mem.1).2 x)).1
      have hδ_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    obtain ⟨ε₁, hε₁, hsub₁⟩ := exists_pos_smul_sub_posSemidef_of_ker_subset hPPT.1 hσ_psd hσ_ker
    obtain ⟨ε₂, hε₂, hsub₂⟩ := exists_pos_smul_sub_posSemidef_of_ker_negDef hPPT.2
      (partialTransposeB_isHermitian hσ_psd.isHermitian) hker_neg
    let ε : ℝ := min ε₁ ε₂
    have hε_pos : 0 < ε := lt_min hε₁ hε₂
    refine ⟨(ε : ℂ) • σ, ?_, ?_, ?_⟩
    · intro h0
      exact hσ_ne ((smul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hε_pos)))
    · have hdil_smul : schurGraphDilate D ((ε : ℂ) • σ) = (ε : ℂ) • schurGraphDilate D σ := by
        simp [schurGraphDilate]
      rw [hdil_smul]
      exact inSchmidtCone_smul_of_nonneg (le_of_lt hε_pos) hσ_cone
    · refine ⟨?_, ?_⟩
      · have hle : ε ≤ ε₁ := min_le_left _ _
        have hsplit : τ - (ε : ℂ) • σ = (τ - (ε₁ : ℂ) • σ) + ((ε₁ - ε : ℝ) : ℂ) • σ := by
          ext i j; simp; ring
        rw [hsplit]
        exact hsub₁.add (hσ_psd.smul (Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr hle], by simp⟩))
      · have hle : ε ≤ ε₂ := min_le_right _ _
        rw [partialTransposeB_sub, partialTransposeB_smul]
        have hsplit : partialTransposeB τ - (ε : ℂ) • partialTransposeB σ =
            (((ε / ε₂ : ℝ) : ℂ) • (partialTransposeB τ - (ε₂ : ℂ) • partialTransposeB σ)) +
            (((1 - ε / ε₂ : ℝ) : ℂ) • partialTransposeB τ) := by
          ext i j
          have hne : (ε₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε₂)
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
          field_simp [hne]; ring
        rw [hsplit]
        have hdiv_nonneg : 0 ≤ ε / ε₂ := div_nonneg (le_of_lt hε_pos) (le_of_lt hε₂)
        have hdiv_le_one : ε / ε₂ ≤ 1 := (div_le_one hε₂).mpr hle
        exact (hsub₂.smul (Complex.nonneg_iff.mpr ⟨by simp [hdiv_nonneg], by simp⟩)).add
          (hPPT.2.smul (Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr hdiv_le_one], by simp⟩))
  -- Step 6: If `-δ_n • P_K ∉ M` for all `n`, Frobenius closest-point separation produces a
  -- nonzero PSD `Q₀` with `Q₀ * partialTransposeB τ = 0` contradicting `hker_pt`!
  · push Not at hhit
    obtain ⟨σ_init, hσ_init_mem⟩ := hS_ne
    have hZ_init : projPT σ_init ∈ M := ⟨σ_init, hσ_init_mem, 0, ⟨Matrix.PosSemidef.zero, by simp⟩, by simp⟩
    -- Note `M` is convex.
    have hM_conv : ∀ {A B}, A ∈ M → B ∈ M → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
        ((1 - t : ℝ) : ℂ) • A + (t : ℂ) • B ∈ M := by
      rintro A B ⟨σ₁, hσ₁, R₁, hR₁, rfl⟩ ⟨σ₂, hσ₂, R₂, hR₂, rfl⟩ t ht0 ht1
      refine ⟨((1 - t : ℝ) : ℂ) • σ₁ + (t : ℂ) • σ₂, ⟨?_, ?_, ?_⟩,
        ((1 - t : ℝ) : ℂ) • R₁ + (t : ℂ) • R₂, ⟨?_, ?_⟩, ?_⟩
      · rw [schurGraphDilate_add]
        have hs1 : schurGraphDilate D (((1 - t : ℝ) : ℂ) • σ₁) = ((1 - t : ℝ) : ℂ) • schurGraphDilate D σ₁ := by
          simp [schurGraphDilate]
        have hs2 : schurGraphDilate D ((t : ℂ) • σ₂) = (t : ℂ) • schurGraphDilate D σ₂ := by
          simp [schurGraphDilate]
        rw [hs1, hs2]
        exact inSchmidtCone_add (inSchmidtCone_smul_of_nonneg (by linarith) hσ₁.1)
          (inSchmidtCone_smul_of_nonneg ht0 hσ₂.1)
      · intro v hv
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hσ₁.2.1 v hv, hσ₂.2.1 v hv,
          smul_zero, smul_zero, add_zero]
      · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
          Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero,
          hσ₁.2.2, hσ₂.2.2]
        ring
      · exact (hR₁.1.smul (Complex.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩)).add
          (hR₂.1.smul (Complex.nonneg_iff.mpr ⟨by simp [ht0], by simp⟩))
      · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, hR₁.2, hR₂.2]
      · simp only [projPT, partialTransposeB_add, partialTransposeB_smul, Matrix.mul_add,
          Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
        abel
    -- For each `n`, construct a unit-Frobenius Hermitian `W_n` with `P_K * W_n * P_K = W_n` and
    -- `frobInner (toFlat W_n) (toFlat Z) ≥ -(1/(n+1)) * frobInner (toFlat W_n) (toFlat P_K)` for all `Z ∈ M`.
    have hsep_seq : ∀ n : ℕ, ∃ W : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        frobSq (toFlat W) = 1 ∧ W.IsHermitian ∧ P_K * W * P_K = W ∧
        ∀ Z ∈ M, -(1 / ((n : ℝ) + 1)) * frobInner (toFlat W) (toFlat P_K) ≤
          frobInner (toFlat W) (toFlat Z) := by
      intro n
      let Xn : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := -(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • P_K)
      let r0 : ℝ := Real.sqrt (frobSq (toFlat (projPT σ_init) - toFlat Xn)) + 1
      let B : Set ((Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ) :=
        (toFlat '' M) ∩ Metric.closedBall (toFlat Xn) (r0 + ‖toFlat (projPT σ_init) - toFlat Xn‖)
      have hB_comp : IsCompact B := (isCompact_closedBall _ _).inter_left hM_closed
      have hinit_B : toFlat (projPT σ_init) ∈ B := by
        refine ⟨⟨projPT σ_init, hZ_init, rfl⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have : 0 ≤ r0 := by dsimp [r0]; positivity
        linarith
      let obj : ((Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ) → ℝ := fun y => frobSq (y - toFlat Xn)
      have hobj_cont : Continuous obj := continuous_frobSq.comp (continuous_id.sub continuous_const)
      obtain ⟨y0, hy0_B, hy0_min⟩ := hB_comp.exists_isMinOn ⟨_, hinit_B⟩ hobj_cont.continuousOn
      obtain ⟨Yn, hYn_M, rfl⟩ := hy0_B.1
      -- `Yn` is a global minimizer on all of `M` because any closer point lies in `B`.
      have hYn_global : ∀ Z ∈ M, frobSq (toFlat Yn - toFlat Xn) ≤ frobSq (toFlat Z - toFlat Xn) := by
        intro Z hZ_M
        by_cases hZ_B : toFlat Z ∈ B
        · exact hy0_min hZ_B
        · have hdist : r0 + ‖toFlat (projPT σ_init) - toFlat Xn‖ < ‖toFlat Z - toFlat Xn‖ := by
            by_contra hle; push Not at hle
            exact hZ_B ⟨⟨Z, hZ_M, rfl⟩, by rw [Metric.mem_closedBall, dist_eq_norm]; exact hle⟩
          have h1 : Real.sqrt (frobSq (toFlat (projPT σ_init) - toFlat Xn)) ≤
              Real.sqrt (frobSq (toFlat Z - toFlat Xn)) := by
            have hnorm := norm_le_sqrt_frobSq (toFlat Z - toFlat Xn)
            have hnn : 0 ≤ ‖toFlat (projPT σ_init) - toFlat Xn‖ := norm_nonneg _
            dsimp [r0] at hdist
            linarith
          have h2 : frobSq (toFlat (projPT σ_init) - toFlat Xn) ≤
              frobSq (toFlat Z - toFlat Xn) := by
            have := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
            rwa [Real.mul_self_sqrt (frobSq_nonneg _), Real.mul_self_sqrt (frobSq_nonneg _)] at this
          exact (hy0_min hinit_B).trans h2
      let Dmat : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := Yn - Xn
      have hD_ne : toFlat Dmat ≠ 0 := by
        intro h0
        have hEq : Yn = Xn := sub_eq_zero.mp (toFlat_injective h0)
        exact hhit n (show Xn ∈ M by rwa [← hEq])
      have hD_pos : 0 < frobSq (toFlat Dmat) :=
        lt_of_le_of_ne (frobSq_nonneg _) fun h => hD_ne ((frobSq_eq_zero_iff _).mp h.symm)
      let d : ℝ := Real.sqrt (frobSq (toFlat Dmat))
      have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
      let Wn : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := ((d⁻¹ : ℝ) : ℂ) • Dmat
      -- Note every `Z ∈ M` is Hermitian and satisfies `P_K * Z * P_K = Z`.
      have hYn_props : Yn.IsHermitian ∧ P_K * Yn * P_K = Yn := by
        obtain ⟨σy, hσy, Ry, hRy, hYn_eq⟩ := hYn_M
        rw [hYn_eq]
        have hσy_psd := posSemidef_of_schurGraphDilate_posSemidef D (inSchmidtCone_posSemidef hσy.1)
        refine ⟨?_, ?_⟩
        · have hptH : (partialTransposeB σy).IsHermitian :=
            partialTransposeB_isHermitian hσy_psd.isHermitian
          exact (isHermitian_projConj hPK_herm hptH).add hRy.1.isHermitian
        · rw [Matrix.mul_add, Matrix.add_mul, hRy.2]
          exact congrArg (· + Ry) (mul_projConj_mul hPK_idem)
      have hXn_props : Xn.IsHermitian ∧ P_K * Xn * P_K = Xn :=
        ⟨(isHermitian_real_smul hPK_herm _).neg, mul_neg_smul_idem hPK_idem _⟩
      refine ⟨Wn, ?_, ?_, ?_, ?_⟩
      · have hsmul_sq : frobSq (toFlat Wn) = d⁻¹ ^ 2 * frobSq (toFlat Dmat) :=
          frobSq_real_smul d⁻¹ Dmat
        rw [hsmul_sq]
        have hd2 : d ^ 2 = frobSq (toFlat Dmat) := Real.sq_sqrt (le_of_lt hD_pos)
        rw [← hd2]; field_simp [ne_of_gt hd_pos]
      · exact isHermitian_real_smul (hYn_props.1.sub hXn_props.1) _
      · show P_K * (((d⁻¹ : ℝ) : ℂ) • (Yn - Xn)) * P_K = ((d⁻¹ : ℝ) : ℂ) • (Yn - Xn)
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          hYn_props.2, hXn_props.2]
      · intro Z hZ_M
        -- First-order optimality: `frobInner (toFlat Dmat) (toFlat Z - toFlat Yn) ≥ 0`.
        have hfirst : 0 ≤ frobInner (toFlat Dmat) (toFlat Z - toFlat Yn) := by
          by_contra hneg; push Not at hneg
          let t : ℝ := min (1 / 2)
            ((-frobInner (toFlat Dmat) (toFlat Z - toFlat Yn)) /
              (frobSq (toFlat Z - toFlat Yn) + 1))
          have ht_pos : 0 < t := lt_min (by norm_num)
            (div_pos (by linarith) (by have := frobSq_nonneg (toFlat Z - toFlat Yn); linarith))
          have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
          have hconv_mem := hM_conv hYn_M hZ_M (le_of_lt ht_pos) ht_le1
          have hle := hYn_global _ hconv_mem
          have hdiff : toFlat (((1 - t : ℝ) : ℂ) • Yn + (t : ℂ) • Z) - toFlat Xn =
              toFlat Dmat + (t : ℂ) • (toFlat Z - toFlat Yn) := by
            ext p; simp [Dmat, toFlat]; ring
          rw [hdiff, frobSq_add_real_smul] at hle
          have ht_le2 : t ≤ (-frobInner (toFlat Dmat) (toFlat Z - toFlat Yn)) /
              (frobSq (toFlat Z - toFlat Yn) + 1) := min_le_right _ _
          have hden_pos : 0 < frobSq (toFlat Z - toFlat Yn) + 1 := by
            have := frobSq_nonneg (toFlat Z - toFlat Yn); linarith
          have hmul : t * (frobSq (toFlat Z - toFlat Yn) + 1) ≤
              -frobInner (toFlat Dmat) (toFlat Z - toFlat Yn) := (le_div_iff₀ hden_pos).mp ht_le2
          have hbad : 2 * t * frobInner (toFlat Dmat) (toFlat Z - toFlat Yn) +
              t ^ 2 * frobSq (toFlat Z - toFlat Yn) < 0 := by nlinarith
          change frobSq (toFlat Dmat) ≤ _ at hle
          linarith
        -- Hence `frobInner Dmat Z ≥ frobInner Dmat Yn = frobInner Dmat Xn + frobSq Dmat > frobInner Dmat Xn`.
        have hlin_sub : frobInner (toFlat Dmat) (toFlat Z - toFlat Yn) =
            frobInner (toFlat Dmat) (toFlat Z) - frobInner (toFlat Dmat) (toFlat Yn) := by
          simp only [frobInner, Pi.sub_apply, star_sub, mul_sub, Complex.sub_re,
            Finset.sum_sub_distrib]
        have hlin_D : frobInner (toFlat Dmat) (toFlat Yn) - frobInner (toFlat Dmat) (toFlat Xn) =
            frobSq (toFlat Dmat) := by
          simp only [frobInner, frobSq, Dmat, toFlat, Matrix.sub_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [Complex.star_def, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
          ring
        have hge_D : frobInner (toFlat Dmat) (toFlat Xn) ≤ frobInner (toFlat Dmat) (toFlat Z) := by
          linarith
        have hscale : ∀ A : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
            frobInner (toFlat Wn) (toFlat A) = d⁻¹ * frobInner (toFlat Dmat) (toFlat A) := fun A => by
          simp only [frobInner, Wn, toFlat, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hXn_inner : frobInner (toFlat Wn) (toFlat Xn) =
            -(1 / ((n : ℝ) + 1)) * frobInner (toFlat Wn) (toFlat P_K) := by
          simp only [frobInner, Xn, toFlat, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
            star_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          have h1 : Wn p.1 p.2 * -(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (starRingEnd ℂ) (P_K p.1 p.2)) =
              ((-(1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * (Wn p.1 p.2 * (starRingEnd ℂ) (P_K p.1 p.2)) := by
            push_cast; ring
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [← hXn_inner, hscale Xn, hscale Z]
        exact mul_le_mul_of_nonneg_left hge_D (inv_nonneg.mpr (le_of_lt hd_pos))
    choose W hW_norm hW_herm hW_proj hW_ineq using hsep_seq
    -- Extract a convergent subsequence `W (φ n) → Q₀` on the compact unit Frobenius sphere!
    have hSphere_comp : IsCompact {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ | frobSq f = 1} := by
      have hcl : IsClosed {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ | frobSq f = 1} :=
        isClosed_eq continuous_frobSq continuous_const
      have hsub : {f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ | frobSq f = 1} ⊆
          Metric.closedBall 0 1 := by
        intro f hf
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖f‖ ≤ Real.sqrt (frobSq f) := norm_le_sqrt_frobSq f
          _ = Real.sqrt 1 := by rw [hf]
          _ = 1 := Real.sqrt_one
      exact (isCompact_closedBall 0 1).of_isClosed_subset hcl hsub
    obtain ⟨fQ, hfQ_mem, φ, hφ_mono, hφ_tendsto⟩ :=
      hSphere_comp.tendsto_subseq (fun n => hW_norm n)
    let Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := ofFlat fQ
    have hQ₀_ne : Q₀ ≠ 0 := by
      intro h0
      have h1 : frobSq fQ = 0 := by
        have : fQ = 0 := by rw [← toFlat_ofFlat fQ]; change toFlat Q₀ = 0; rw [h0]; rfl
        rw [this]; exact (frobSq_eq_zero_iff 0).mpr rfl
      have h2 : frobSq fQ = 1 := hfQ_mem
      linarith
    have hQ₀_herm : Q₀.IsHermitian := by
      ext i j
      have ht1 : Filter.Tendsto (fun n => star (W (φ n) j i)) Filter.atTop (nhds (star (Q₀ j i))) :=
        Complex.continuous_conj.continuousAt.tendsto.comp
          ((continuous_apply (j, i)).continuousAt.tendsto.comp hφ_tendsto)
      have ht2 : Filter.Tendsto (fun n => W (φ n) i j) Filter.atTop (nhds (Q₀ i j)) :=
        (continuous_apply (i, j)).continuousAt.tendsto.comp hφ_tendsto
      have heq_n : (fun n => star (W (φ n) j i)) = fun n => W (φ n) i j := by
        ext n
        have := congr_fun (congr_fun (hW_herm (φ n)).eq i) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [heq_n] at ht1
      simpa [Matrix.conjTranspose_apply] using tendsto_nhds_unique ht1 ht2
    have hQ₀_proj : P_K * Q₀ * P_K = Q₀ := by
      ext i j
      have hcont_entry : Continuous fun f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ =>
          (P_K * ofFlat f * P_K) i j := by
        simp only [Matrix.mul_apply, ofFlat, Matrix.of_apply]
        refine continuous_finsetSum _ fun k _ => Continuous.mul ?_ continuous_const
        exact continuous_finsetSum _ fun l _ => Continuous.mul continuous_const (continuous_apply (l, k))
      have ht1 : Filter.Tendsto (fun n => W (φ n) i j) Filter.atTop (nhds ((P_K * Q₀ * P_K) i j)) := by
        have h := hcont_entry.continuousAt.tendsto.comp hφ_tendsto
        simpa [Function.comp_def, ofFlat_toFlat, hW_proj] using h
      have ht2 : Filter.Tendsto (fun n => W (φ n) i j) Filter.atTop (nhds (Q₀ i j)) :=
        (continuous_apply (i, j)).continuousAt.tendsto.comp hφ_tendsto
      exact tendsto_nhds_unique ht1 ht2
    have hQ₀_ker_pt : Q₀ * partialTransposeB τ = 0 := by
      rw [← hQ₀_proj, Matrix.mul_assoc, hPK_pt, Matrix.mul_zero]
    -- Limit of the separating inequality: `∀ Z ∈ M, 0 ≤ frobInner (toFlat Q₀) (toFlat Z)`.
    have hQ₀_M : ∀ Z ∈ M, 0 ≤ frobInner (toFlat Q₀) (toFlat Z) := by
      intro Z hZ_M
      have hcont_in : ∀ A : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
          Continuous fun f : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ => frobInner f (toFlat A) := by
        intro A; unfold frobInner
        exact continuous_finsetSum _ fun p _ =>
          Complex.continuous_re.comp ((continuous_apply p).mul continuous_const)
      have htZ := (hcont_in Z).continuousAt.tendsto.comp hφ_tendsto
      have htP := (hcont_in P_K).continuousAt.tendsto.comp hφ_tendsto
      have hinv : Filter.Tendsto (fun n : ℕ => -(1 / ((φ n : ℝ) + 1))) Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ)
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hnat
        simpa using h1.neg
      have hlhs : Filter.Tendsto
          (fun n => -(1 / ((φ n : ℝ) + 1)) * frobInner (toFlat (W (φ n))) (toFlat P_K))
          Filter.atTop (nhds 0) := by
        simpa using hinv.mul htP
      have hle := le_of_tendsto_of_tendsto hlhs htZ
        (Filter.Eventually.of_forall fun n => hW_ineq (φ n) Z hZ_M)
      simpa [Q₀, toFlat_ofFlat] using hle
    -- Deduce `Q₀.PosSemidef` by testing `Z = projPT σ_init + t • pureProj (P_K x)` as `t → ∞`.
    have hQ₀_psd : Q₀.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hQ₀_herm, fun x => ?_⟩
      have hre : 0 ≤ (star x ⬝ᵥ Q₀.mulVec x).re := by
        let px := P_K.mulVec x
        have hR_mem : pureProj px ∈ Pos_K := by
          refine ⟨pureProj_posSemidef px, ?_⟩
          ext i j
          have hpx_fix : P_K.mulVec px = px := by
            dsimp [px]; rw [Matrix.mulVec_mulVec, hPK_idem]
          have h1 : (P_K * pureProj px * P_K) i j =
              P_K.mulVec px i * star (P_K.mulVec px j) := by
            simp only [Matrix.mul_apply, pureProj, Matrix.mulVec, dotProduct, Finset.sum_mul,
              Finset.mul_sum, star_sum, star_mul']
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have haj : star (P_K j a) = P_K a j := by
              have := congr_fun (congr_fun hPK_herm.eq a) j
              simpa [Matrix.conjTranspose_apply] using this
            rw [haj]; ring
          rw [h1, hpx_fix]; rfl
        have hnonneg_t : ∀ t : ℝ, 0 ≤ t →
            0 ≤ frobInner (toFlat Q₀) (toFlat (projPT σ_init)) +
              t * frobInner (toFlat Q₀) (toFlat (pureProj px)) := by
          intro t ht
          have hZt : projPT σ_init + (t : ℂ) • pureProj px ∈ M :=
            ⟨σ_init, hσ_init_mem, (t : ℂ) • pureProj px,
              ⟨hR_mem.1.smul (Complex.nonneg_iff.mpr ⟨by simp [ht], by simp⟩),
               by rw [Matrix.mul_smul, Matrix.smul_mul, hR_mem.2]⟩, rfl⟩
          have h := hQ₀_M _ hZt
          have hlin : frobInner (toFlat Q₀) (toFlat (projPT σ_init + (t : ℂ) • pureProj px)) =
              frobInner (toFlat Q₀) (toFlat (projPT σ_init)) +
                t * frobInner (toFlat Q₀) (toFlat (pureProj px)) := by
            simp only [frobInner, toFlat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
              star_add, star_mul', Complex.star_def, Complex.conj_ofReal, mul_add, Complex.add_re,
              Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun p _ => ?_
            have h1 : Q₀ p.1 p.2 * ((t : ℂ) * (starRingEnd ℂ) (pureProj px p.1 p.2)) =
                (t : ℂ) * (Q₀ p.1 p.2 * (starRingEnd ℂ) (pureProj px p.1 p.2)) := by ring
            rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rwa [hlin] at h
        have hinner_nonneg : 0 ≤ frobInner (toFlat Q₀) (toFlat (pureProj px)) := by
          by_contra hneg; push Not at hneg
          let t : ℝ := (|frobInner (toFlat Q₀) (toFlat (projPT σ_init))| + 1) /
            (-frobInner (toFlat Q₀) (toFlat (pureProj px)))
          have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
          have h0 := hnonneg_t t (le_of_lt ht_pos)
          have hmul : t * frobInner (toFlat Q₀) (toFlat (pureProj px)) =
              -(|frobInner (toFlat Q₀) (toFlat (projPT σ_init))| + 1) := by
            dsimp [t]; field_simp [ne_of_lt hneg]
          linarith [le_abs_self (frobInner (toFlat Q₀) (toFlat (projPT σ_init)))]
        rw [← trace_mul_re_eq_frobInner_of_isHermitian (pureProj_posSemidef px).isHermitian,
          trace_mul_pureProj] at hinner_nonneg
        have hquad_eq : star x ⬝ᵥ Q₀.mulVec x = star px ⬝ᵥ Q₀.mulVec px := by
          conv_lhs => rw [← hQ₀_proj]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          change star x ⬝ᵥ P_K.mulVec (Q₀.mulVec px) = star (P_K.mulVec x) ⬝ᵥ Q₀.mulVec px
          generalize Q₀.mulVec px = z
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
            star_sum, star_mul']
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hij : star (P_K i j) = P_K j i := by
            have := congr_fun (congr_fun hPK_herm.eq j) i
            simpa [Matrix.conjTranspose_apply] using this
          rw [hij]; ring
        rwa [hquad_eq]
      exact Complex.nonneg_iff.mpr ⟨hre, (star_dotProduct_mulVec_im_eq_zero_of_isHermitian hQ₀_herm x).symm⟩
    -- Finally, invoke `hker_pt Q₀` to obtain `v` with `Re ⟨τ v, Q₀^{T_B} (τ v)⟩ < 0`, contradicting `hQ₀_M`!
    obtain ⟨v, hsr_v, hneg_v⟩ := hker_pt Q₀ hQ₀_psd hQ₀_ne hQ₀_ker_pt
    let y := τ.mulVec v
    have hy_ne : y ≠ 0 := by
      intro h0; simp [y, h0] at hneg_v
    have hy_pos : 0 < vecNormSq y :=
      lt_of_le_of_ne (vecNormSq_nonneg y) fun h => hy_ne ((vecNormSq_eq_zero_iff y).mp h.symm)
    let c : ℝ := (vecNormSq y)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hy_pos
    let σy : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := (c : ℂ) • pureProj y
    have hσy_mem : σy ∈ S_norm := by
      refine ⟨?_, ?_, ?_⟩
      · have hdil : schurGraphDilate D σy =
            pureProj ((Real.sqrt c : ℂ) • (schurGraphMatrix D).mulVec y) := by
          ext p q
          simp only [schurGraphDilate, σy, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
            pureProj, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
          have hG : (schurGraphMatrix D * pureProj y * (schurGraphMatrix D)ᴴ) p q =
              (schurGraphMatrix D).mulVec y p * (starRingEnd ℂ) ((schurGraphMatrix D).mulVec y q) := by
            simp only [Matrix.mul_apply, pureProj, Matrix.mulVec, dotProduct,
              Matrix.conjTranspose_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
              Complex.star_def]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hG]
          have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hc_pos)]
          calc (c : ℂ) * ((schurGraphMatrix D).mulVec y p * (starRingEnd ℂ) ((schurGraphMatrix D).mulVec y q))
              = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) *
                  ((schurGraphMatrix D).mulVec y p * (starRingEnd ℂ) ((schurGraphMatrix D).mulVec y q)) := by
                rw [hsq]
            _ = (Real.sqrt c : ℂ) * (schurGraphMatrix D).mulVec y p *
                  ((Real.sqrt c : ℂ) * (starRingEnd ℂ) ((schurGraphMatrix D).mulVec y q)) := by ring
        rw [hdil]
        exact inSchmidtCone_pureProj (hasSchmidtRankAtMost_smul _ hsr_v)
      · intro x hx
        dsimp [σy]
        rw [Matrix.smul_mulVec, pureProj_mulVec]
        have hdot : star y ⬝ᵥ x = 0 := by
          dsimp [y]
          have h1 : star (τ.mulVec v) ⬝ᵥ x = star v ⬝ᵥ τ.mulVec x := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
              star_sum, star_mul']
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hji : star (τ j i) = τ i j := by
              have := congr_fun (congr_fun hPPT.1.isHermitian.eq i) j
              simpa [Matrix.conjTranspose_apply] using this
            rw [hji]; ring
          rw [h1, hx, dotProduct_zero]
        rw [hdot, zero_smul, smul_zero]
      · have htr : (pureProj y).trace.re = vecNormSq y := by
          have h1 : (pureProj y).trace = star y ⬝ᵥ y := by
            simpa [Matrix.one_mul] using trace_mul_pureProj (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) y
          rw [h1, star_dotProduct_self_re]
        dsimp [σy]
        rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, htr]
        exact inv_mul_cancel₀ (ne_of_gt hy_pos)
    have hZy_M : projPT σy ∈ M :=
      ⟨σy, hσy_mem, 0, ⟨Matrix.PosSemidef.zero, by simp⟩, by simp⟩
    have hnonneg_y := hQ₀_M _ hZy_M
    have hproj_herm : (projPT σy).IsHermitian := by
      have hσy_psd := posSemidef_of_schurGraphDilate_posSemidef D (inSchmidtCone_posSemidef hσy_mem.1)
      exact isHermitian_projConj hPK_herm (partialTransposeB_isHermitian hσy_psd.isHermitian)
    rw [← trace_mul_re_eq_frobInner_of_isHermitian hproj_herm] at hnonneg_y
    have htr_eq : (Q₀ * projPT σy).trace = (c : ℂ) * (star y ⬝ᵥ (partialTransposeB Q₀).mulVec y) := by
      calc (Q₀ * projPT σy).trace
          = (Q₀ * (P_K * partialTransposeB σy * P_K)).trace := rfl
        _ = ((Q₀ * (P_K * partialTransposeB σy)) * P_K).trace := by rw [← Matrix.mul_assoc]
        _ = (P_K * (Q₀ * (P_K * partialTransposeB σy))).trace := Matrix.trace_mul_comm _ _
        _ = (P_K * Q₀ * P_K * partialTransposeB σy).trace := by simp only [Matrix.mul_assoc]
        _ = (Q₀ * partialTransposeB σy).trace := by rw [hQ₀_proj]
        _ = (partialTransposeB Q₀ * σy).trace := trace_mul_partialTransposeB Q₀ σy
        _ = (c : ℂ) * (partialTransposeB Q₀ * pureProj y).trace := by
            dsimp [σy]; rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
        _ = (c : ℂ) * (star y ⬝ᵥ (partialTransposeB Q₀).mulVec y) := by
            rw [trace_mul_pureProj]
    rw [htr_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnonneg_y
    have hneg_prod : c * (star y ⬝ᵥ (partialTransposeB Q₀).mulVec y).re < 0 :=
      mul_neg_of_pos_of_neg hc_pos hneg_v
    linarith

/-- **Master Kernel-PT Witness Reduction of Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)**:
to prove both `QutritQuquartTwoPositiveMapsDecomposable` and `¬ QutritQuquartPPTSchmidtNumberThree`
unconditionally, it suffices to show that for every entangled `2 ⊗ 4` PPT operator `τ`, every
nonzero PSD `Q₀` supported in `ker(partialTransposeB τ)`, and every `D : Fin 2 → M_4(ℂ)`, there
exists `y ∈ range(τ)` with `HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec y)` and
`Re ⟨y, Q₀^{T_B} y⟩ < 0`. -/
theorem qutritQuquartQuestion39_of_forall_ker_pt_witness_neg
    (hker_pt : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * partialTransposeB τ = 0 →
        ∃ v : Fin 2 × Fin 4 → ℂ,
          HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (τ.mulVec v)) ∧
          (star (τ.mulVec v) ⬝ᵥ (partialTransposeB Q₀).mulVec (τ.mulVec v)).re < 0) :
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ∧
    (∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
      IsPPT ρ → InSchmidtCone 2 ρ) := by
  have hdil : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → InSchmidtCone 2 (schurGraphDilate D τ) := fun D τ hPPT =>
    inSchmidtCone_two_schurGraphDilate_of_forall_ppt_descent D
      (fun τ' hPPT' hsep' hr4' hpt4' =>
        exists_ppt_descent_of_forall_ker_pt_witness_neg D hPPT' hr4'
          (hker_pt D τ' hPPT' hsep' hr4' hpt4'))
      hPPT
  exact ⟨fun Φ h2 => isDecomposableMap_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
           (fun D τ hPPT _ _ _ => hdil D τ hPPT) Φ h2,
         fun ρ hP => inSchmidtCone_two_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
           (fun D τ hPPT _ _ _ => hdil D τ hPPT) ρ hP⟩

end TruthMines.QuquartPPTSchmidtNumber
