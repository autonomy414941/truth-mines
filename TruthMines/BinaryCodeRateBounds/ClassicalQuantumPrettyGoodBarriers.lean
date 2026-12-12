import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Classical–Quantum Pretty-Good-Criterion Embeddings and Structural Rate Barriers

Pure-kernel formalization of exact block-isometric channel embeddings and sharp infinite-dimensional
barriers for the August–September 2026 classical–quantum (cq) and Horn–channel frameworks on
binary code rate–distance bounds (Alrabiah & Guruswami, `arXiv:2608.09347`; Gay, Jeronimo, & Liu,
`arXiv:2608.20287`; Barg, `arXiv:2609.01860`).
-/

set_option autoImplicit false

namespace TruthMines.BinaryCodeRateBounds

open scoped BigOperators Matrix
open Set

/-! ## Self-contained mean-value monotonicity and convexity criteria on closed intervals -/

/-- Strict monotonicity on `[a, b]` from continuity on `[a, b]` and a positive derivative on
`(a, b)`, proved directly via Lagrange's mean value theorem (`exists_hasDerivAt_eq_slope`). -/
theorem strictMonoOn_Icc_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 < f' x) :
    StrictMonoOn f (Icc a b) := by
  intro x hx y hy hxy
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy
    (hfc.mono (Icc_subset_Icc hx.1 hy.2))
    (fun z hz => hff' z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
  have hc_mem : c ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  have hfc_pos : 0 < f' c := hpos c hc_mem
  rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr hxy)] at hfc_pos
  linarith

private theorem convexOn_Icc_step_ordered {f f' : ℝ → ℝ} {a b x y u v : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hff' : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hmono : ∀ za ∈ Ioo a b, ∀ zb ∈ Ioo a b, za < zb → f' za ≤ f' zb)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y)
    (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) :
    f (u * x + v * y) ≤ u * f x + v * f y := by
  set z := u * x + v * y
  have hxz_eq : z - x = v * (y - x) := by dsimp [z]; linear_combination x * huv
  have hyz_eq : y - z = u * (y - x) := by dsimp [z]; linear_combination -y * huv
  have hxz : x < z := by
    have : 0 < v * (y - x) := mul_pos hv (sub_pos.mpr hxy)
    linarith
  have hzy : z < y := by
    have : 0 < u * (y - x) := mul_pos hu (sub_pos.mpr hxy)
    linarith
  obtain ⟨ca, hca, hsa⟩ := exists_hasDerivAt_eq_slope f f' hxz
    (hfc.mono (Icc_subset_Icc hx.1 (le_trans (le_of_lt hzy) hy.2)))
    (fun w hw => hff' w ⟨lt_of_le_of_lt hx.1 hw.1, lt_of_lt_of_le (lt_trans hw.2 hzy) hy.2⟩)
  obtain ⟨cb, hcb, hsb⟩ := exists_hasDerivAt_eq_slope f f' hzy
    (hfc.mono (Icc_subset_Icc (le_trans hx.1 (le_of_lt hxz)) hy.2))
    (fun w hw => hff' w ⟨lt_of_le_of_lt hx.1 (lt_trans hxz hw.1), lt_of_lt_of_le hw.2 hy.2⟩)
  have hca_mem : ca ∈ Ioo a b :=
    ⟨lt_of_le_of_lt hx.1 hca.1, lt_of_lt_of_le (lt_trans hca.2 hzy) hy.2⟩
  have hcb_mem : cb ∈ Ioo a b :=
    ⟨lt_of_le_of_lt hx.1 (lt_trans hxz hcb.1), lt_of_lt_of_le hcb.2 hy.2⟩
  have hle_deriv : f' ca ≤ f' cb := hmono ca hca_mem cb hcb_mem (lt_trans hca.2 hcb.1)
  rw [hsa, hsb, div_le_div_iff₀ (sub_pos.mpr hxz) (sub_pos.mpr hzy), hxz_eq, hyz_eq] at hle_deriv
  have hdiff_pos : 0 < y - x := sub_pos.mpr hxy
  have hcancel : (f z - f x) * u ≤ (f y - f z) * v := by
    nlinarith
  have hsum_f : (u + v) * f z ≤ u * f x + v * f y := by linarith
  rwa [huv, one_mul] at hsum_f

/-- Convexity on `[a, b]` from continuity on `[a, b]` and nondecreasing derivative on `(a, b)`. -/
theorem convexOn_Icc_of_hasDerivAt_mono {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : ∀ xa ∈ Ioo a b, ∀ xb ∈ Ioo a b, xa < xb → f' xa ≤ f' xb) :
    ConvexOn ℝ (Icc a b) f := by
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv_one : v = 1 := by linarith
    subst hv_one; simp
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · have hu_one : u = 1 := by linarith
      subst hu_one; simp
    · rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact convexOn_Icc_step_ordered hfc hff' hmono hx hy hxy hu_pos hv_pos huv
      · have hcomb : u * x + v * x = x := by linear_combination x * huv
        have hcomb_f : u * f x + v * f x = f x := by linear_combination (f x) * huv
        rw [hcomb, hcomb_f]
      · have hswap := convexOn_Icc_step_ordered hfc hff' hmono hy hx hyx hv_pos hu_pos
          (by linarith)
        have hcomm : v * y + u * x = u * x + v * y := by ring
        rw [hcomm] at hswap
        linarith

/-! ## Binary entropy and asymptotic rate–distance benchmark functions -/

/-- Binary Shannon entropy `H(p) = (-p ln p - (1 - p) ln(1 - p)) / ln 2`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  (-(p * Real.log p) - (1 - p) * Real.log (1 - p)) / Real.log (2 : ℝ)

/-- Binary Johnson radius `J(δ) = (1 - √(1 - 2 δ)) / 2`. -/
noncomputable def johnsonRadius (δ : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - (2 : ℝ) * δ)) / (2 : ℝ)

/-- Elias–Bassalygo asymptotic rate upper bound `1 - H(J(δ))`. -/
noncomputable def eliasBassalygoRate (δ : ℝ) : ℝ :=
  1 - binaryEntropy (johnsonRadius δ)

/-- Argument `1 / 2 - √(δ (1 - δ))` of the first MRRW bound. -/
noncomputable def firstMrrwArg (δ : ℝ) : ℝ :=
  (1 : ℝ) / (2 : ℝ) - Real.sqrt (δ * (1 - δ))

/-- First McEliece–Rodemich–Rumsey–Welch (MRRW) asymptotic rate bound `H(1/2 - √(δ(1 - δ)))`. -/
noncomputable def firstMrrwRate (δ : ℝ) : ℝ :=
  binaryEntropy (firstMrrwArg δ)

/-- Overlap-to-entropy profile `g(u) = H((1 - √(1 - u²)) / 2)` governing commuting Horn–channel
pairs and pure-state channels. -/
noncomputable def hornOverlapEntropy (u : ℝ) : ℝ :=
  binaryEntropy ((1 - Real.sqrt (1 - u ^ 2)) / (2 : ℝ))

/-- Error-to-entropy profile `f(t) = H(J(t)) = H((1 - √(1 - 2 t)) / 2)` governing commuting
classical–quantum channels. -/
noncomputable def classicalErrorEntropy (t : ℝ) : ℝ :=
  binaryEntropy (johnsonRadius t)

theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

theorem binaryEntropy_half : binaryEntropy ((1 : ℝ) / (2 : ℝ)) = 1 := by
  unfold binaryEntropy
  have hhalf : (1 : ℝ) - (1 : ℝ) / (2 : ℝ) = (1 : ℝ) / (2 : ℝ) := by norm_num
  rw [hhalf, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
  have hlog_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog_ne]
  ring

theorem binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  unfold binaryEntropy
  have hsub : 1 - (1 - p) = p := by ring
  rw [hsub]
  ring

theorem continuous_binaryEntropy : Continuous binaryEntropy := by
  unfold binaryEntropy
  have hfirst : Continuous (fun p : ℝ => -(p * Real.log p)) :=
    Real.continuous_mul_log.neg
  have hsecond : Continuous (fun p : ℝ => (1 - p) * Real.log (1 - p)) :=
    Continuous.comp Real.continuous_mul_log (continuous_const.sub continuous_id)
  exact (hfirst.sub hsecond).div_const _

theorem hasDerivAt_binaryEntropy {p : ℝ} (hp_pos : 0 < p) (hp_lt : p < 1) :
    HasDerivAt binaryEntropy ((Real.log (1 - p) - Real.log p) / Real.log (2 : ℝ)) p := by
  unfold binaryEntropy
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hq_ne : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp_lt)
  have hd_first : HasDerivAt (fun x : ℝ => -(x * Real.log x)) (-(Real.log p + 1)) p := by
    exact (Real.hasDerivAt_mul_log hp_ne).neg
  have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    have hc := (hasDerivAt_id' p).const_sub (1 : ℝ)
    simpa using hc
  have hd_second : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
      (-(Real.log (1 - p) + 1)) p := by
    have hc := (Real.hasDerivAt_mul_log hq_ne).comp p hd_sub
    have hfn : ((fun x : ℝ => x * Real.log x) ∘ fun x : ℝ => 1 - x) =
        fun x : ℝ => (1 - x) * Real.log (1 - x) := rfl
    rw [hfn] at hc
    convert hc using 1
    ring
  have hd_diff : HasDerivAt (fun x : ℝ => -(x * Real.log x) - (1 - x) * Real.log (1 - x))
      (Real.log (1 - p) - Real.log p) p := by
    have hs := hd_first.sub hd_second
    have hfn : ((fun x : ℝ => -(x * Real.log x)) - fun x : ℝ => (1 - x) * Real.log (1 - x)) =
        fun x : ℝ => -(x * Real.log x) - (1 - x) * Real.log (1 - x) := rfl
    rw [hfn] at hs
    convert hs using 1
    ring
  exact hd_diff.div_const (Real.log (2 : ℝ))

/-- `binaryEntropy` is strictly increasing on `[0, 1 / 2]`. -/
theorem strictMonoOn_binaryEntropy_half :
    StrictMonoOn binaryEntropy (Icc (0 : ℝ) ((1 : ℝ) / (2 : ℝ))) := by
  refine strictMonoOn_Icc_of_hasDerivAt_pos
    continuous_binaryEntropy.continuousOn
    (fun x hx => hasDerivAt_binaryEntropy hx.1 (by linarith [hx.2])) ?_
  intro x hx
  have hlog_lt : Real.log x < Real.log (1 - x) :=
    Real.log_lt_log hx.1 (by linarith [hx.2])
  have hlog_two : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact div_pos (sub_pos.mpr hlog_lt) hlog_two

/-! ## Block-isometric output-symmetric cq-channel embedding (Alrabiah–Guruswami §1.2) -/

/-- The `2m × 2m` Hermitian unitary involution `J = diag(I_m, -I_m)` on `Idx ⊕ Idx`. -/
def blockSymmetryInvolution (Idx : Type) [DecidableEq Idx] :
    Matrix (Sum Idx Idx) (Sum Idx Idx) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Output state `σ_zero(A, B) = [A², A B; B A, B²]` on `Idx ⊕ Idx`. -/
def blockChannelZero {Idx : Type} [Fintype Idx] (A B : Matrix Idx Idx ℝ) :
    Matrix (Sum Idx Idx) (Sum Idx Idx) ℝ :=
  Matrix.fromBlocks (A * A) (A * B) (B * A) (B * B)

/-- Output state `σ_one(A, B) = [A², -A B; -B A, B²]` on `Idx ⊕ Idx`. -/
def blockChannelOne {Idx : Type} [Fintype Idx] (A B : Matrix Idx Idx ℝ) :
    Matrix (Sum Idx Idx) (Sum Idx Idx) ℝ :=
  Matrix.fromBlocks (A * A) (-(A * B)) (-(B * A)) (B * B)

/-- Rectangular factor `Y = [A; B]` satisfying `Y Yᵀ = σ_zero` and `Yᵀ Y = A² + B²`. -/
def blockChannelFactor {Idx : Type} (A B : Matrix Idx Idx ℝ) :
    Matrix (Sum Idx Idx) Idx ℝ :=
  fun i j => Sum.casesOn i (fun ia => A ia j) (fun ib => B ib j)

/-- Moore–Penrose inverse square root `(σ_zero + σ_one)^{-1/2} = (1 / √2) diag(A⁺, B⁺)`. -/
noncomputable def blockSumInvSqrt {Idx : Type} (Ainv Binv : Matrix Idx Idx ℝ) :
    Matrix (Sum Idx Idx) (Sum Idx Idx) ℝ :=
  ((1 : ℝ) / Real.sqrt (2 : ℝ)) • Matrix.fromBlocks Ainv 0 0 Binv

theorem trace_fromBlocks_eq {Idx : Type} [Fintype Idx]
    (P Q R S : Matrix Idx Idx ℝ) :
    Matrix.trace (Matrix.fromBlocks P Q R S) = Matrix.trace P + Matrix.trace S := by
  simp [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks]

theorem blockSymmetryInvolution_transpose (Idx : Type) [DecidableEq Idx] :
    (blockSymmetryInvolution Idx)ᵀ = blockSymmetryInvolution Idx := by
  simp [blockSymmetryInvolution, Matrix.fromBlocks_transpose]

theorem blockSymmetryInvolution_sq (Idx : Type) [Fintype Idx] [DecidableEq Idx] :
    blockSymmetryInvolution Idx * blockSymmetryInvolution Idx = 1 := by
  unfold blockSymmetryInvolution
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- **Output Symmetry of the Block CQ Channel**: `J σ_zero J = σ_one`. -/
theorem blockChannel_output_symmetric {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (A B : Matrix Idx Idx ℝ) :
    blockSymmetryInvolution Idx * blockChannelZero A B * blockSymmetryInvolution Idx =
      blockChannelOne A B := by
  unfold blockSymmetryInvolution blockChannelZero blockChannelOne
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

theorem blockChannelFactor_outer_and_inner {Idx : Type} [Fintype Idx]
    {A B : Matrix Idx Idx ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    blockChannelFactor A B * (blockChannelFactor A B)ᵀ = blockChannelZero A B ∧
      (blockChannelFactor A B)ᵀ * blockChannelFactor A B = A * A + B * B := by
  constructor
  · ext i j
    rcases i with ia | ib <;> rcases j with ja | jb
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, blockChannelFactor, blockChannelZero,
        Matrix.fromBlocks_apply₁₁]
      congr 1; ext k; rw [← Matrix.transpose_apply A k ja, hA]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, blockChannelFactor, blockChannelZero,
        Matrix.fromBlocks_apply₁₂]
      congr 1; ext k; rw [← Matrix.transpose_apply B k jb, hB]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, blockChannelFactor, blockChannelZero,
        Matrix.fromBlocks_apply₂₁]
      congr 1; ext k; rw [← Matrix.transpose_apply A k ja, hA]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, blockChannelFactor, blockChannelZero,
        Matrix.fromBlocks_apply₂₂]
      congr 1; ext k; rw [← Matrix.transpose_apply B k jb, hB]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, blockChannelFactor,
      Fintype.sum_sum_type]
    congr 1
    · congr 1; ext k; rw [← Matrix.transpose_apply A i k, hA]
    · congr 1; ext k; rw [← Matrix.transpose_apply B i k, hB]

theorem blockChannel_traces_eq_one {Idx : Type} [Fintype Idx]
    {A B : Matrix Idx Idx ℝ} (htr : Matrix.trace (A * A) + Matrix.trace (B * B) = 1) :
    Matrix.trace (blockChannelZero A B) = 1 ∧ Matrix.trace (blockChannelOne A B) = 1 := by
  simp [blockChannelZero, blockChannelOne, trace_fromBlocks_eq, htr]

theorem blockChannel_sum_eq_twice_directSum {Idx : Type} [Fintype Idx]
    (A B : Matrix Idx Idx ℝ) :
    blockChannelZero A B + blockChannelOne A B =
      Matrix.fromBlocks ((2 : ℝ) • (A * A)) 0 0 ((2 : ℝ) • (B * B)) := by
  unfold blockChannelZero blockChannelOne
  rw [Matrix.fromBlocks_add]
  simp [two_smul]

/-- **Exact Block-Isometric PGM Bit-Error Identity (`p_e = (1 - 2 tr(A B)) / 2`)**. -/
theorem blockChannel_pgm_error_eq_half_sub_overlap {Idx : Type} [Fintype Idx]
    (A B Ainv Binv : Matrix Idx Idx ℝ)
    (htr : Matrix.trace (A * A) + Matrix.trace (B * B) = 1)
    (hA_comm : A * Ainv = Ainv * A) (hA_mp : A * Ainv * A = A)
    (hB_comm : B * Binv = Binv * B) (hB_mp : B * Binv * B = B) :
    Matrix.trace (blockChannelZero A B * blockSumInvSqrt Ainv Binv *
      blockChannelOne A B * blockSumInvSqrt Ainv Binv) =
      (1 - (2 : ℝ) * Matrix.trace (A * B)) / (2 : ℝ) := by
  have hAAinv : A * A * Ainv = A := by
    calc
      A * A * Ainv = A * (A * Ainv) := by rw [Matrix.mul_assoc]
      _ = A * (Ainv * A) := by rw [hA_comm]
      _ = A * Ainv * A := by rw [← Matrix.mul_assoc]
      _ = A := hA_mp
  have hBBinv : B * B * Binv = B := by
    calc
      B * B * Binv = B * (B * Binv) := by rw [Matrix.mul_assoc]
      _ = B * (Binv * B) := by rw [hB_comm]
      _ = B * Binv * B := by rw [← Matrix.mul_assoc]
      _ = B := hB_mp
  unfold blockSumInvSqrt blockChannelZero blockChannelOne
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have hsqrt_sq : ((1 : ℝ) / Real.sqrt (2 : ℝ)) * ((1 : ℝ) / Real.sqrt (2 : ℝ)) =
      (1 : ℝ) / (2 : ℝ) := by
    have hsq : Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ) = (2 : ℝ) :=
      Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  rw [hsqrt_sq]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg]
  rw [trace_fromBlocks_eq]
  rw [hAAinv, hBBinv]
  rw [Matrix.add_mul, Matrix.neg_mul, Matrix.add_mul, Matrix.neg_mul]
  have htop_left : A * (A * A) * Ainv = A * A := by
    calc
      A * (A * A) * Ainv = A * (A * A * Ainv) := by simp only [Matrix.mul_assoc]
      _ = A * A := by rw [hAAinv]
  have hbot_right : B * (B * B) * Binv = B * B := by
    calc
      B * (B * B) * Binv = B * (B * B * Binv) := by simp only [Matrix.mul_assoc]
      _ = B * B := by rw [hBBinv]
  have htop_cross : A * B * Binv * (B * A) * Ainv = A * B * (A * Ainv) := by
    calc
      A * B * Binv * (B * A) * Ainv
          = A * (B * Binv * B) * (A * Ainv) := by simp only [Matrix.mul_assoc]
      _ = A * B * (A * Ainv) := by rw [hB_mp]
  have hbot_cross : B * A * Ainv * (A * B) * Binv = B * A * (B * Binv) := by
    calc
      B * A * Ainv * (A * B) * Binv
          = B * (A * Ainv * A) * (B * Binv) := by simp only [Matrix.mul_assoc]
      _ = B * A * (B * Binv) := by rw [hA_mp]
  rw [htop_left, hbot_right, htop_cross, hbot_cross,
    Matrix.trace_add, Matrix.trace_neg, Matrix.trace_add, Matrix.trace_neg]
  have htr_top : Matrix.trace (A * B * (A * Ainv)) = Matrix.trace (A * B) := by
    calc
      Matrix.trace (A * B * (A * Ainv))
          = Matrix.trace ((A * Ainv) * (A * B)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((A * Ainv * A) * B) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (A * B) := by rw [hA_mp]
  have htr_bot : Matrix.trace (B * A * (B * Binv)) = Matrix.trace (A * B) := by
    calc
      Matrix.trace (B * A * (B * Binv))
          = Matrix.trace ((B * Binv) * (B * A)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((B * Binv * B) * A) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (B * A) := by rw [hB_mp]
      _ = Matrix.trace (A * B) := Matrix.trace_mul_comm B A
  rw [htr_top, htr_bot]
  linarith

/-! ## Pure-state cq-channel barrier: sharp first-MRRW ceiling across all dimensions -/

/-- **Pure-State CQ-Channel First-MRRW Barrier (`arXiv:2608.09347`, Section 1.1)**. -/
theorem pureState_cq_holevo_ge_firstMrrwRate {c δ : ℝ}
    (hc_nonneg : 0 ≤ c) (hc_le_one : c ≤ 1)
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ))
    (hpe : (1 - Real.sqrt (1 - c ^ 2)) / (2 : ℝ) ≤ δ) :
    firstMrrwRate δ ≤ binaryEntropy ((1 - c) / (2 : ℝ)) := by
  unfold firstMrrwRate firstMrrwArg
  have hsqrt_ge : 1 - (2 : ℝ) * δ ≤ Real.sqrt (1 - c ^ 2) := by linarith
  have hlhs_pos : 0 < 1 - (2 : ℝ) * δ := by linarith
  have hsq_le : (1 - (2 : ℝ) * δ) ^ 2 ≤ 1 - c ^ 2 := by
    have hpow : (1 - (2 : ℝ) * δ) ^ 2 ≤ Real.sqrt (1 - c ^ 2) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlhs_pos) hsqrt_ge 2
    have hc_sq : 0 ≤ 1 - c ^ 2 := by nlinarith
    rwa [Real.sq_sqrt hc_sq] at hpow
  have hc_sq_bound : c ^ 2 ≤ (4 : ℝ) * (δ * (1 - δ)) := by linarith
  have hc_bound : c ≤ (2 : ℝ) * Real.sqrt (δ * (1 - δ)) := by
    have hprod_nonneg : 0 ≤ δ * (1 - δ) := mul_nonneg (le_of_lt hδ_pos) (by linarith)
    have hrhs_sq : ((2 : ℝ) * Real.sqrt (δ * (1 - δ))) ^ 2 = (4 : ℝ) * (δ * (1 - δ)) := by
      calc
        ((2 : ℝ) * Real.sqrt (δ * (1 - δ))) ^ 2 = (4 : ℝ) * Real.sqrt (δ * (1 - δ)) ^ 2 := by ring
        _ = (4 : ℝ) * (δ * (1 - δ)) := by rw [Real.sq_sqrt hprod_nonneg]
    rw [← hrhs_sq] at hc_sq_bound
    nlinarith [sq_nonneg (c + (2 : ℝ) * Real.sqrt (δ * (1 - δ))), Real.sqrt_nonneg (δ * (1 - δ))]
  have harg_le : (1 : ℝ) / (2 : ℝ) - Real.sqrt (δ * (1 - δ)) ≤ (1 - c) / (2 : ℝ) := by linarith
  have hsqrt_lt_half : Real.sqrt (δ * (1 - δ)) < (1 : ℝ) / (2 : ℝ) := by
    have hlt_sq : δ * (1 - δ) < ((1 : ℝ) / (2 : ℝ)) ^ 2 := by
      have hpos_sq : ((1 : ℝ) / (2 : ℝ) - δ) ^ 2 > 0 := sq_pos_of_ne_zero (by linarith)
      linarith
    exact (Real.sqrt_lt' (by norm_num)).mpr hlt_sq
  have hmem_left : (1 : ℝ) / (2 : ℝ) - Real.sqrt (δ * (1 - δ)) ∈
      Icc (0 : ℝ) ((1 : ℝ) / (2 : ℝ)) := by
    refine ⟨by linarith, ?_⟩
    have hnn : 0 ≤ Real.sqrt (δ * (1 - δ)) := Real.sqrt_nonneg _
    linarith
  have hmem_right : (1 - c) / (2 : ℝ) ∈ Icc (0 : ℝ) ((1 : ℝ) / (2 : ℝ)) :=
    ⟨by linarith, by linarith⟩
  exact strictMonoOn_binaryEntropy_half.monotoneOn hmem_left hmem_right harg_le

theorem pureState_psc_attains_firstMrrwRate {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ)) :
    let c := (2 : ℝ) * Real.sqrt (δ * (1 - δ))
    (1 - Real.sqrt (1 - c ^ 2)) / (2 : ℝ) = δ ∧
      binaryEntropy ((1 - c) / (2 : ℝ)) = firstMrrwRate δ := by
  dsimp
  have hprod_nonneg : 0 ≤ δ * (1 - δ) := mul_nonneg (le_of_lt hδ_pos) (by linarith)
  have hsq : 1 - ((2 : ℝ) * Real.sqrt (δ * (1 - δ))) ^ 2 = (1 - (2 : ℝ) * δ) ^ 2 := by
    have hs : Real.sqrt (δ * (1 - δ)) ^ 2 = δ * (1 - δ) := Real.sq_sqrt hprod_nonneg
    calc
      1 - ((2 : ℝ) * Real.sqrt (δ * (1 - δ))) ^ 2
          = 1 - (4 : ℝ) * Real.sqrt (δ * (1 - δ)) ^ 2 := by ring
      _ = 1 - (4 : ℝ) * (δ * (1 - δ)) := by rw [hs]
      _ = (1 - (2 : ℝ) * δ) ^ 2 := by ring
  constructor
  · rw [hsq, Real.sqrt_sq (by linarith)]
    ring
  · unfold firstMrrwRate firstMrrwArg
    congr 1
    ring

/-! ## Infinite-dimensional commuting Horn–channel barrier (first-MRRW lock across all `m ≥ 1`) -/

theorem two_mul_lt_log_one_add_div_one_sub {v : ℝ} (hv_pos : 0 < v) (hv_lt : v < 1) :
    (2 : ℝ) * v < Real.log ((1 + v) / (1 - v)) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - (2 : ℝ) * x
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) v) := by
    refine ((ContinuousOn.sub ?_ ?_).sub (continuous_const.mul continuous_id).continuousOn)
    · exact ContinuousOn.log (continuous_const.add continuous_id).continuousOn
        (fun x hx => ne_of_gt (by linarith [hx.1]))
    · exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
        (fun x hx => ne_of_gt (by linarith [hx.2]))
  have hmono : StrictMonoOn f (Icc (0 : ℝ) v) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos hf_cont
      (f' := fun x => ((2 : ℝ) * x ^ 2) / (1 - x ^ 2)) ?_ ?_
    · intro x hx
      have hadd_pos : 0 < 1 + x := by linarith [hx.1]
      have hsub_pos : 0 < 1 - x := by linarith [hx.2]
      have hd_add : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
      have hd_sub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
      have hd_la : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
        hd_add.log (ne_of_gt hadd_pos)
      have hd_lb : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
        hd_sub.log (ne_of_gt hsub_pos)
      have hd_lc : HasDerivAt (fun y : ℝ => (2 : ℝ) * y) (2 : ℝ) x := by
        simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
      have hd := (hd_la.sub hd_lb).sub hd_lc
      have hfn : (((fun y : ℝ => Real.log (1 + y)) - fun y : ℝ => Real.log (1 - y)) -
          fun y : ℝ => (2 : ℝ) * y) = f := rfl
      rw [hfn] at hd
      convert hd using 1
      have hna : 1 + x ≠ 0 := ne_of_gt hadd_pos
      have hnb : 1 - x ≠ 0 := ne_of_gt hsub_pos
      have hnc : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      field_simp [hna, hnb, hnc]
      ring
    · intro x hx
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hnum : 0 < (2 : ℝ) * x ^ 2 := mul_pos two_pos (sq_pos_of_pos hx.1)
      exact div_pos hnum hden
  have hlt : f 0 < f v := hmono ⟨le_rfl, le_of_lt hv_pos⟩ ⟨le_of_lt hv_pos, le_rfl⟩ hv_pos
  have hf_zero : f 0 = 0 := by simp [f]
  rw [hf_zero] at hlt
  dsimp [f] at hlt
  rw [Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
  linarith

theorem hornOverlapEntropy_eq_binaryEntropy {q : ℝ} (hq_nonneg : 0 ≤ q) (hq_le_one : q ≤ 1) :
    hornOverlapEntropy ((2 : ℝ) * Real.sqrt (q * (1 - q))) = binaryEntropy q := by
  unfold hornOverlapEntropy
  have hprod : 0 ≤ q * (1 - q) := mul_nonneg hq_nonneg (sub_nonneg.mpr hq_le_one)
  have hsq : 1 - ((2 : ℝ) * Real.sqrt (q * (1 - q))) ^ 2 = (1 - (2 : ℝ) * q) ^ 2 := by
    calc
      1 - ((2 : ℝ) * Real.sqrt (q * (1 - q))) ^ 2
          = 1 - (4 : ℝ) * Real.sqrt (q * (1 - q)) ^ 2 := by ring
      _ = 1 - (4 : ℝ) * (q * (1 - q)) := by rw [Real.sq_sqrt hprod]
      _ = (1 - (2 : ℝ) * q) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]
  by_cases hhalf : q ≤ (1 : ℝ) / (2 : ℝ)
  · rw [abs_of_nonneg (by linarith)]
    congr 1; ring
  · have hgt : (1 : ℝ) / (2 : ℝ) < q := lt_of_not_ge hhalf
    rw [abs_of_neg (by linarith), ← binaryEntropy_symm q]
    congr 1; ring

theorem hornOverlapEntropy_at_threshold (δ : ℝ) :
    hornOverlapEntropy (1 - (2 : ℝ) * δ) = firstMrrwRate δ := by
  unfold hornOverlapEntropy firstMrrwRate firstMrrwArg
  have hsq : 1 - (1 - (2 : ℝ) * δ) ^ 2 = (4 : ℝ) * (δ * (1 - δ)) := by ring
  rw [hsq, Real.sqrt_mul (by norm_num), show Real.sqrt (4 : ℝ) = (2 : ℝ) by norm_num]
  congr 1; ring

theorem hasDerivAt_hornOverlapEntropy {u : ℝ} (hu_pos : 0 < u) (hu_lt : u < 1) :
    HasDerivAt hornOverlapEntropy
      ((u / ((2 : ℝ) * Real.sqrt (1 - u ^ 2))) *
        (Real.log ((1 + Real.sqrt (1 - u ^ 2)) / (1 - Real.sqrt (1 - u ^ 2))) /
          Real.log (2 : ℝ))) u := by
  set v := Real.sqrt (1 - u ^ 2)
  have h_one_sub : 0 < 1 - u ^ 2 := by nlinarith
  have hv_pos : 0 < v := Real.sqrt_pos.mpr h_one_sub
  have hv_lt : v < 1 := (Real.sqrt_lt' one_pos).mpr (by nlinarith)
  have hq_pos : 0 < (1 - v) / (2 : ℝ) := by linarith
  have hq_lt : (1 - v) / (2 : ℝ) < 1 := by linarith
  have hd_inner_poly : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-((2 : ℝ) * u)) u := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℝ) * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    exact hpow.const_sub (1 : ℝ)
  have hd_v : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (-u / v) u := by
    have hc := hd_inner_poly.sqrt (ne_of_gt h_one_sub)
    convert hc using 1
    change -u / Real.sqrt (1 - u ^ 2) = -((2 : ℝ) * u) / ((2 : ℝ) * Real.sqrt (1 - u ^ 2))
    have hv_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := ne_of_gt hv_pos
    field_simp [hv_ne]
  have hd_arg : HasDerivAt (fun x : ℝ => (1 - Real.sqrt (1 - x ^ 2)) / (2 : ℝ))
      (u / ((2 : ℝ) * v)) u := by
    have hc := (hd_v.const_sub (1 : ℝ)).div_const (2 : ℝ)
    convert hc using 1
    have hv_ne : v ≠ 0 := ne_of_gt hv_pos
    field_simp [hv_ne]
  have hd_ent := (hasDerivAt_binaryEntropy hq_pos hq_lt).comp u hd_arg
  have hfn : (binaryEntropy ∘ fun x : ℝ => (1 - Real.sqrt (1 - x ^ 2)) / (2 : ℝ)) =
      hornOverlapEntropy := rfl
  rw [hfn] at hd_ent
  convert hd_ent using 1
  have hratio : (1 - (1 - v) / (2 : ℝ)) / ((1 - v) / (2 : ℝ)) = (1 + v) / (1 - v) := by
    have hsub_ne : 1 - v ≠ 0 := ne_of_gt (by linarith)
    field_simp [hsub_ne]; ring
  rw [← Real.log_div (ne_of_gt (by linarith)) (ne_of_gt hq_pos), hratio]
  ring

theorem strictMonoOn_hornOverlapEntropy :
    StrictMonoOn hornOverlapEntropy (Icc (0 : ℝ) 1) := by
  have hcont : ContinuousOn hornOverlapEntropy (Icc (0 : ℝ) 1) := by
    unfold hornOverlapEntropy
    refine continuous_binaryEntropy.comp_continuousOn ?_
    exact ((continuous_const.sub (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_pow 2)))).div_const _).continuousOn
  refine strictMonoOn_Icc_of_hasDerivAt_pos hcont
    (fun u hu => hasDerivAt_hornOverlapEntropy hu.1 hu.2) ?_
  intro u hu
  have h_one_sub : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hv_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h_one_sub
  have hv_lt : Real.sqrt (1 - u ^ 2) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by nlinarith [hu.1, hu.2])
  have hlog_pos : 0 < Real.log ((1 + Real.sqrt (1 - u ^ 2)) /
      (1 - Real.sqrt (1 - u ^ 2))) :=
    lt_trans (by positivity) (two_mul_lt_log_one_add_div_one_sub hv_pos hv_lt)
  have hlog_two : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact mul_pos (div_pos hu.1 (by positivity)) (div_pos hlog_pos hlog_two)

theorem convexOn_hornOverlapEntropy :
    ConvexOn ℝ (Icc (0 : ℝ) 1) hornOverlapEntropy := by
  have hcont : ContinuousOn hornOverlapEntropy (Icc (0 : ℝ) 1) := by
    unfold hornOverlapEntropy
    refine continuous_binaryEntropy.comp_continuousOn ?_
    exact ((continuous_const.sub (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_pow 2)))).div_const _).continuousOn
  refine convexOn_Icc_of_hasDerivAt_mono hcont
    (fun u hu => hasDerivAt_hornOverlapEntropy hu.1 hu.2) ?_
  intro ua hua ub hub hlt
  let psi : ℝ → ℝ := fun v =>
    (Real.sqrt (1 - v ^ 2) / ((2 : ℝ) * v)) *
      (Real.log ((1 + v) / (1 - v)) / Real.log (2 : ℝ))
  set va := Real.sqrt (1 - ua ^ 2)
  set vb := Real.sqrt (1 - ub ^ 2)
  have hvb_pos : 0 < vb := Real.sqrt_pos.mpr (by nlinarith [hub.1, hub.2])
  have hva_lt : va < 1 := (Real.sqrt_lt' one_pos).mpr (by nlinarith [hua.1, hua.2])
  have hv_lt : vb < va := Real.sqrt_lt_sqrt (by nlinarith [hub.1, hub.2])
    (by nlinarith [hua.1, hub.1, hlt])
  have hpsi_eq : ∀ {u : ℝ} (hup : 0 < u) (_ : u < 1),
      psi (Real.sqrt (1 - u ^ 2)) =
        (u / ((2 : ℝ) * Real.sqrt (1 - u ^ 2))) *
          (Real.log ((1 + Real.sqrt (1 - u ^ 2)) / (1 - Real.sqrt (1 - u ^ 2))) /
            Real.log (2 : ℝ)) := by
    intro u hup hul
    dsimp [psi]
    have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
    have hu_eq : Real.sqrt (1 - Real.sqrt (1 - u ^ 2) ^ 2) = u := by
      rw [hsq, show 1 - (1 - u ^ 2) = u ^ 2 by ring, Real.sqrt_sq (le_of_lt hup)]
    rw [hu_eq]
  rw [← hpsi_eq hua.1 hua.2, ← hpsi_eq hub.1 hub.2]
  have hpsi_cont : ContinuousOn psi (Icc vb va) := by
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.div ?_ ?_ (fun x hx => ne_of_gt (by linarith [hx.1]))
      · exact (Real.continuous_sqrt.comp
          (continuous_const.sub (continuous_pow 2))).continuousOn
      · exact (continuous_const.mul continuous_id).continuousOn
    · refine (ContinuousOn.log ?_ ?_).div_const _
      · exact ContinuousOn.div (continuous_const.add continuous_id).continuousOn
          (continuous_const.sub continuous_id).continuousOn
          (fun x hx => ne_of_gt (by linarith [hx.2]))
      · intro x hx
        exact ne_of_gt (div_pos (by linarith [hx.1]) (by linarith [hx.2]))
  have hneg_mono : StrictMonoOn (fun v => -psi v) (Icc vb va) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos hpsi_cont.neg
      (f' := fun v => (Real.log ((1 + v) / (1 - v)) - (2 : ℝ) * v) /
        ((2 : ℝ) * v ^ 2 * Real.sqrt (1 - v ^ 2) * Real.log (2 : ℝ))) ?_ ?_
    · intro v hv
      have hv_pos : 0 < v := lt_trans hvb_pos hv.1
      have hv_lt_one : v < 1 := lt_trans hv.2 hva_lt
      have h_one_v : 0 < 1 - v ^ 2 := by nlinarith
      have hadd : 0 < 1 + v := by linarith
      have hsub : 0 < 1 - v := by linarith
      have hd_num : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
          (-v / Real.sqrt (1 - v ^ 2)) v := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℝ) * v) v := by
          simpa using hasDerivAt_pow 2 v
        have hpoly := hp.const_sub (1 : ℝ)
        have hc := hpoly.sqrt (ne_of_gt h_one_v)
        convert hc using 1
        have hs_ne : Real.sqrt (1 - v ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h_one_v)
        field_simp [hs_ne]
      have hd_den : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) (2 : ℝ) v := by
        simpa using (hasDerivAt_id' v).const_mul (2 : ℝ)
      have hd_frac : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2) / ((2 : ℝ) * x))
          (-1 / ((2 : ℝ) * v ^ 2 * Real.sqrt (1 - v ^ 2))) v := by
        have hq := hd_num.fun_div hd_den (ne_of_gt (by positivity))
        convert hq using 1
        have hs_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr h_one_v
        have hs_sq : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (le_of_lt h_one_v)
        have hv_ne : v ≠ 0 := ne_of_gt hv_pos
        have hs_ne : Real.sqrt (1 - v ^ 2) ≠ 0 := ne_of_gt hs_pos
        field_simp [hv_ne, hs_ne]
        nlinarith [hs_sq]
      have hd_log : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)) / Real.log (2 : ℝ))
          (((2 : ℝ) / (1 - v ^ 2)) / Real.log (2 : ℝ)) v := by
        have hd_add : HasDerivAt (fun x : ℝ => 1 + x) 1 v := by
          simpa using (hasDerivAt_id' v).const_add (1 : ℝ)
        have hd_sub_x : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
          simpa using (hasDerivAt_id' v).const_sub (1 : ℝ)
        have hd_quot := hd_add.fun_div hd_sub_x (ne_of_gt hsub)
        have hd_l := (hd_quot.log (ne_of_gt (div_pos hadd hsub))).div_const (Real.log (2 : ℝ))
        convert hd_l using 1
        have hna : 1 + v ≠ 0 := ne_of_gt hadd
        have hnb : 1 - v ≠ 0 := ne_of_gt hsub
        have hnc : 1 - v ^ 2 ≠ 0 := ne_of_gt h_one_v
        field_simp [hna, hnb, hnc]; ring
      have hd_prod := (hd_frac.mul hd_log).neg
      have hfn : (-((fun x : ℝ => Real.sqrt (1 - x ^ 2) / ((2 : ℝ) * x)) *
          fun x : ℝ => Real.log ((1 + x) / (1 - x)) / Real.log (2 : ℝ))) =
          fun v => -psi v := rfl
      rw [hfn] at hd_prod
      convert hd_prod using 1
      have hv_ne : v ≠ 0 := ne_of_gt hv_pos
      have hs_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr h_one_v
      have hs_ne : Real.sqrt (1 - v ^ 2) ≠ 0 := ne_of_gt hs_pos
      have h_one_v_ne : 1 - v ^ 2 ≠ 0 := ne_of_gt h_one_v
      have hs_sq : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (le_of_lt h_one_v)
      have hlog_two_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      field_simp [hv_ne, hs_ne, h_one_v_ne, hlog_two_ne]
      nlinarith [hs_sq]
    · intro v hv
      have hv_pos : 0 < v := lt_trans hvb_pos hv.1
      have hv_lt_one : v < 1 := lt_trans hv.2 hva_lt
      have hnum : 0 < Real.log ((1 + v) / (1 - v)) - (2 : ℝ) * v :=
        sub_pos.mpr (two_mul_lt_log_one_add_div_one_sub hv_pos hv_lt_one)
      have h_one_v : 0 < 1 - v ^ 2 := by nlinarith
      have hs_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr h_one_v
      have hlog_two : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      exact div_pos hnum (by positivity)
  have hlt_neg := hneg_mono ⟨le_rfl, le_of_lt hv_lt⟩ ⟨le_of_lt hv_lt, le_rfl⟩ hv_lt
  linarith

/-- **Infinite-Dimensional Commuting Horn–Channel Barrier (`CommutingHornChannelBarrier`)**. -/
theorem commuting_hornChannel_ge_firstMrrwRate {Idx : Type} [Fintype Idx]
    (a b : Idx → ℝ) {δ : ℝ}
    (ha : ∀ i : Idx, 0 ≤ a i) (hb : ∀ i : Idx, 0 ≤ b i)
    (htr : (∑ i : Idx, (a i + b i)) = 1)
    (_hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ))
    (hgam : 1 - (2 : ℝ) * δ ≤ (2 : ℝ) * (∑ i : Idx, Real.sqrt (a i * b i))) :
    firstMrrwRate δ ≤
      ∑ i : Idx, (if a i + b i = 0 then 0 else (a i + b i) * binaryEntropy (b i / (a i + b i))) := by
  let w : Idx → ℝ := fun i => a i + b i
  let u : Idx → ℝ := fun i => if w i = 0 then 0 else (2 : ℝ) * Real.sqrt (a i * b i) / w i
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset Idx), 0 ≤ w i := fun i _ => add_nonneg (ha i) (hb i)
  have hu_mem : ∀ i ∈ (Finset.univ : Finset Idx), u i ∈ Icc (0 : ℝ) 1 := by
    intro i _
    dsimp [u, w]
    by_cases hw_zero : a i + b i = 0
    · simp [hw_zero]
    · simp only [hw_zero, ↓reduceIte]
      have hw_pos : 0 < a i + b i := lt_of_le_of_ne (add_nonneg (ha i) (hb i)) (Ne.symm hw_zero)
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hw_pos]
      have hsq : ((2 : ℝ) * Real.sqrt (a i * b i)) ^ 2 ≤ (a i + b i) ^ 2 := by
        have hs : Real.sqrt (a i * b i) ^ 2 = a i * b i :=
          Real.sq_sqrt (mul_nonneg (ha i) (hb i))
        nlinarith [sq_nonneg (a i - b i)]
      nlinarith [Real.sqrt_nonneg (a i * b i)]
  have hjensen := convexOn_hornOverlapEntropy.map_sum_le hw_nonneg htr hu_mem
  simp only [smul_eq_mul] at hjensen
  have hsum_wu : (∑ i : Idx, w i * u i) = (2 : ℝ) * (∑ i : Idx, Real.sqrt (a i * b i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [u, w]
    by_cases hw_zero : a i + b i = 0
    · have ha_zero : a i = 0 := by linarith [ha i, hb i]
      simp [ha_zero]
    · simp only [hw_zero, ↓reduceIte]
      field_simp [hw_zero]
  have hsum_ent : (∑ i : Idx, w i * hornOverlapEntropy (u i)) =
      ∑ i : Idx, (if a i + b i = 0 then 0 else (a i + b i) * binaryEntropy (b i / (a i + b i))) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [u, w]
    by_cases hw_zero : a i + b i = 0
    · simp [hw_zero]
    · simp only [hw_zero, ↓reduceIte]
      congr 1
      have hw_pos : 0 < a i + b i := lt_of_le_of_ne (add_nonneg (ha i) (hb i)) (Ne.symm hw_zero)
      set q := b i / (a i + b i)
      have hq_nonneg : 0 ≤ q := div_nonneg (hb i) (le_of_lt hw_pos)
      have hq_le_one : q ≤ 1 := (div_le_one hw_pos).mpr (by linarith [ha i])
      have hu_eq : (2 : ℝ) * Real.sqrt (a i * b i) / (a i + b i) =
          (2 : ℝ) * Real.sqrt (q * (1 - q)) := by
        have h_one_sub_q : 1 - q = a i / (a i + b i) := by
          dsimp [q]; field_simp [hw_zero]; ring
        rw [h_one_sub_q]
        have hprod : q * (a i / (a i + b i)) = (a i * b i) / (a i + b i) ^ 2 := by
          dsimp [q]
          field_simp [hw_zero]
        rw [hprod, Real.sqrt_div (mul_nonneg (ha i) (hb i)), Real.sqrt_sq (le_of_lt hw_pos)]
        ring
      rw [hu_eq, hornOverlapEntropy_eq_binaryEntropy hq_nonneg hq_le_one]
  rw [hsum_wu] at hjensen
  rw [← hsum_ent]
  have hgam_le_one : (2 : ℝ) * (∑ i : Idx, Real.sqrt (a i * b i)) ≤ 1 := by
    rw [← hsum_wu]
    calc
      (∑ i : Idx, w i * u i) ≤ ∑ i : Idx, w i * 1 :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hu_mem i hi).2 (hw_nonneg i hi))
      _ = 1 := by simpa [mul_one] using htr
  have hmono := strictMonoOn_hornOverlapEntropy.monotoneOn
    ⟨by linarith, by linarith⟩ ⟨by linarith, hgam_le_one⟩ hgam
  rw [hornOverlapEntropy_at_threshold δ] at hmono
  exact le_trans hmono hjensen

/-! ## Classical commuting cq-channel barrier: sharp Elias–Bassalygo ceiling -/

theorem classicalErrorEntropy_eq_binaryEntropy (q : ℝ) :
    classicalErrorEntropy ((2 : ℝ) * q * (1 - q)) = binaryEntropy q := by
  unfold classicalErrorEntropy johnsonRadius
  have hsq : 1 - (2 : ℝ) * ((2 : ℝ) * q * (1 - q)) = (1 - (2 : ℝ) * q) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]
  by_cases hhalf : q ≤ (1 : ℝ) / (2 : ℝ)
  · rw [abs_of_nonneg (by linarith)]
    congr 1; ring
  · have hgt : (1 : ℝ) / (2 : ℝ) < q := lt_of_not_ge hhalf
    rw [abs_of_neg (by linarith), ← binaryEntropy_symm q]
    congr 1; ring

theorem hasDerivAt_classicalErrorEntropy {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < (1 : ℝ) / (2 : ℝ)) :
    HasDerivAt classicalErrorEntropy
      (((1 : ℝ) / ((2 : ℝ) * Real.sqrt (1 - (2 : ℝ) * t))) *
        (Real.log ((1 + Real.sqrt (1 - (2 : ℝ) * t)) / (1 - Real.sqrt (1 - (2 : ℝ) * t))) /
          Real.log (2 : ℝ))) t := by
  set v := Real.sqrt (1 - (2 : ℝ) * t)
  have h_one_sub : 0 < 1 - (2 : ℝ) * t := by linarith
  have hv_pos : 0 < v := Real.sqrt_pos.mpr h_one_sub
  have hv_lt : v < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hr_pos : 0 < (1 - v) / (2 : ℝ) := by linarith
  have hr_lt : (1 - v) / (2 : ℝ) < 1 := by linarith
  have hd_lin : HasDerivAt (fun x : ℝ => 1 - (2 : ℝ) * x) (-(2 : ℝ)) t := by
    have hm : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) (2 : ℝ) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    exact hm.const_sub (1 : ℝ)
  have hd_v : HasDerivAt (fun x : ℝ => Real.sqrt (1 - (2 : ℝ) * x)) (-1 / v) t := by
    have hc := hd_lin.sqrt (ne_of_gt h_one_sub)
    convert hc using 1
    change -1 / Real.sqrt (1 - (2 : ℝ) * t) = -(2 : ℝ) / ((2 : ℝ) * Real.sqrt (1 - (2 : ℝ) * t))
    have hv_ne : Real.sqrt (1 - (2 : ℝ) * t) ≠ 0 := ne_of_gt hv_pos
    field_simp [hv_ne]
  have hd_arg : HasDerivAt johnsonRadius ((1 : ℝ) / ((2 : ℝ) * v)) t := by
    unfold johnsonRadius
    have hc := (hd_v.const_sub (1 : ℝ)).div_const (2 : ℝ)
    convert hc using 1
    have hv_ne : v ≠ 0 := ne_of_gt hv_pos
    field_simp [hv_ne]
  have hd_ent := (hasDerivAt_binaryEntropy hr_pos hr_lt).comp t hd_arg
  have hfn : (binaryEntropy ∘ johnsonRadius) = classicalErrorEntropy := rfl
  rw [hfn] at hd_ent
  convert hd_ent using 1
  have hratio : (1 - (1 - v) / (2 : ℝ)) / ((1 - v) / (2 : ℝ)) = (1 + v) / (1 - v) := by
    have hsub_ne : 1 - v ≠ 0 := ne_of_gt (by linarith)
    field_simp [hsub_ne]; ring
  rw [← Real.log_div (ne_of_gt (by linarith)) (ne_of_gt hr_pos), hratio]
  ring

theorem strictMonoOn_classicalErrorEntropy :
    StrictMonoOn classicalErrorEntropy (Icc (0 : ℝ) ((1 : ℝ) / (2 : ℝ))) := by
  have hcont : ContinuousOn classicalErrorEntropy (Icc (0 : ℝ) ((1 : ℝ) / (2 : ℝ))) := by
    unfold classicalErrorEntropy johnsonRadius
    exact (continuous_binaryEntropy.comp
      ((continuous_const.sub (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_const.mul continuous_id)))).div_const _)).continuousOn
  refine strictMonoOn_Icc_of_hasDerivAt_pos hcont
    (fun t ht => hasDerivAt_classicalErrorEntropy ht.1 ht.2) ?_
  intro t ht
  have hv_pos : 0 < Real.sqrt (1 - (2 : ℝ) * t) := Real.sqrt_pos.mpr (by linarith [ht.2])
  have hv_lt : Real.sqrt (1 - (2 : ℝ) * t) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by linarith [ht.1])
  have hlog_pos : 0 < Real.log ((1 + Real.sqrt (1 - (2 : ℝ) * t)) /
      (1 - Real.sqrt (1 - (2 : ℝ) * t))) :=
    lt_trans (by positivity) (two_mul_lt_log_one_add_div_one_sub hv_pos hv_lt)
  have hlog_two : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact mul_pos (div_pos one_pos (by positivity)) (div_pos hlog_pos hlog_two)

theorem log_one_add_div_one_sub_lt_two_div {v : ℝ} (hv_pos : 0 < v) (hv_lt : v < 1) :
    Real.log ((1 + v) / (1 - v)) < ((2 : ℝ) * v) / (1 - v ^ 2) := by
  let k : ℝ → ℝ := fun x => ((2 : ℝ) * x) / (1 - x ^ 2) - Real.log ((1 + x) / (1 - x))
  have hk_cont : ContinuousOn k (Icc (0 : ℝ) v) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
        (continuous_const.sub (continuous_pow 2)).continuousOn ?_
      intro x hx; exact ne_of_gt (by nlinarith [hx.1, hx.2])
    · refine ContinuousOn.log ?_ ?_
      · exact ContinuousOn.div (continuous_const.add continuous_id).continuousOn
          (continuous_const.sub continuous_id).continuousOn
          (fun x hx => ne_of_gt (by linarith [hx.2]))
      · intro x hx
        exact ne_of_gt (div_pos (by linarith [hx.1]) (by linarith [hx.2]))
  have hk_mono : StrictMonoOn k (Icc (0 : ℝ) v) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos hk_cont
      (f' := fun x => ((4 : ℝ) * x ^ 2) / (1 - x ^ 2) ^ 2) ?_ ?_
    · intro x hx
      have hadd : 0 < 1 + x := by linarith [hx.1]
      have hsub : 0 < 1 - x := by linarith [hx.2]
      have h_one_x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hd_num : HasDerivAt (fun y : ℝ => (2 : ℝ) * y) (2 : ℝ) x := by
        simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
      have hd_den : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-((2 : ℝ) * x)) x := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2) ((2 : ℝ) * x) x := by
          simpa using hasDerivAt_pow 2 x
        exact hp.const_sub (1 : ℝ)
      have hd_q := hd_num.fun_div hd_den (ne_of_gt h_one_x)
      have hd_add : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
      have hd_sub_x : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
      have hd_quot := hd_add.fun_div hd_sub_x (ne_of_gt hsub)
      have hd_l := hd_quot.log (ne_of_gt (div_pos hadd hsub))
      have hd_all := hd_q.sub hd_l
      have hfn : ((fun y : ℝ => ((2 : ℝ) * y) / (1 - y ^ 2)) -
          fun y : ℝ => Real.log ((1 + y) / (1 - y))) = k := rfl
      rw [hfn] at hd_all
      convert hd_all using 1
      have hna : 1 + x ≠ 0 := ne_of_gt hadd
      have hnb : 1 - x ≠ 0 := ne_of_gt hsub
      have hnc : 1 - x ^ 2 ≠ 0 := ne_of_gt h_one_x
      field_simp [hna, hnb, hnc]; ring
    · intro x hx
      have h_one_x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hnum : 0 < (4 : ℝ) * x ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hx.1)
      exact div_pos hnum (sq_pos_of_pos h_one_x)
  have hlt := hk_mono ⟨le_rfl, le_of_lt hv_pos⟩ ⟨le_of_lt hv_pos, le_rfl⟩ hv_pos
  have hk_zero : k 0 = 0 := by simp [k]
  rw [hk_zero] at hlt
  dsimp [k] at hlt
  linarith

theorem concaveOn_classicalErrorEntropy :
    ConcaveOn ℝ (Icc (0 : ℝ) ((1 : ℝ) / (2 : ℝ))) classicalErrorEntropy := by
  rw [← neg_convexOn_iff]
  have hcont : ContinuousOn (fun t => -classicalErrorEntropy t)
      (Icc (0 : ℝ) ((1 : ℝ) / (2 : ℝ))) := by
    unfold classicalErrorEntropy johnsonRadius
    exact (continuous_binaryEntropy.comp
      ((continuous_const.sub (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_const.mul continuous_id)))).div_const _)).neg.continuousOn
  refine convexOn_Icc_of_hasDerivAt_mono hcont
    (fun t ht => (hasDerivAt_classicalErrorEntropy ht.1 ht.2).neg) ?_
  intro ta hta tb htb hlt
  rw [neg_le_neg_iff]
  let eta : ℝ → ℝ := fun v =>
    ((1 : ℝ) / ((2 : ℝ) * v)) * (Real.log ((1 + v) / (1 - v)) / Real.log (2 : ℝ))
  set va := Real.sqrt (1 - (2 : ℝ) * ta)
  set vb := Real.sqrt (1 - (2 : ℝ) * tb)
  have hvb_pos : 0 < vb := Real.sqrt_pos.mpr (by linarith [htb.2])
  have hva_lt : va < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith [hta.1])
  have hv_lt : vb < va := Real.sqrt_lt_sqrt (by linarith [htb.2]) (by linarith [hlt])
  change eta vb ≤ eta va
  have heta_cont : ContinuousOn eta (Icc vb va) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.div continuousOn_const
        (continuous_const.mul continuous_id).continuousOn
        (fun x hx => ne_of_gt (by linarith [hx.1]))
    · refine (ContinuousOn.log ?_ ?_).div_const _
      · exact ContinuousOn.div (continuous_const.add continuous_id).continuousOn
          (continuous_const.sub continuous_id).continuousOn
          (fun x hx => ne_of_gt (by linarith [hx.2]))
      · intro x hx
        exact ne_of_gt (div_pos (by linarith [hx.1]) (by linarith [hx.2]))
  have heta_mono : StrictMonoOn eta (Icc vb va) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos heta_cont
      (f' := fun v => (((2 : ℝ) * v) / (1 - v ^ 2) - Real.log ((1 + v) / (1 - v))) /
        ((2 : ℝ) * v ^ 2 * Real.log (2 : ℝ))) ?_ ?_
    · intro v hv
      have hv_pos : 0 < v := lt_trans hvb_pos hv.1
      have hv_lt_one : v < 1 := lt_trans hv.2 hva_lt
      have hadd : 0 < 1 + v := by linarith
      have hsub : 0 < 1 - v := by linarith
      have h_one_v : 0 < 1 - v ^ 2 := by nlinarith
      have hd_inv : HasDerivAt (fun x : ℝ => (1 : ℝ) / ((2 : ℝ) * x))
          (-(1 : ℝ) / ((2 : ℝ) * v ^ 2)) v := by
        have hd_two : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) (2 : ℝ) v := by
          simpa using (hasDerivAt_id' v).const_mul (2 : ℝ)
        have hc := (hasDerivAt_const v (1 : ℝ)).fun_div hd_two (ne_of_gt (by positivity))
        convert hc using 1
        have hv_ne : v ≠ 0 := ne_of_gt hv_pos
        field_simp [hv_ne]; ring
      have hd_log : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)) / Real.log (2 : ℝ))
          (((2 : ℝ) / (1 - v ^ 2)) / Real.log (2 : ℝ)) v := by
        have hd_add : HasDerivAt (fun x : ℝ => 1 + x) 1 v := by
          simpa using (hasDerivAt_id' v).const_add (1 : ℝ)
        have hd_sub_x : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
          simpa using (hasDerivAt_id' v).const_sub (1 : ℝ)
        have hd_quot := hd_add.fun_div hd_sub_x (ne_of_gt hsub)
        have hd_l := (hd_quot.log (ne_of_gt (div_pos hadd hsub))).div_const (Real.log (2 : ℝ))
        convert hd_l using 1
        have hna : 1 + v ≠ 0 := ne_of_gt hadd
        have hnb : 1 - v ≠ 0 := ne_of_gt hsub
        have hnc : 1 - v ^ 2 ≠ 0 := ne_of_gt h_one_v
        field_simp [hna, hnb, hnc]; ring
      have hd_prod := hd_inv.mul hd_log
      have hfn : ((fun x : ℝ => (1 : ℝ) / ((2 : ℝ) * x)) *
          fun x : ℝ => Real.log ((1 + x) / (1 - x)) / Real.log (2 : ℝ)) = eta := rfl
      rw [hfn] at hd_prod
      convert hd_prod using 1
      have hv_ne : v ≠ 0 := ne_of_gt hv_pos
      have h_one_v_ne : 1 - v ^ 2 ≠ 0 := ne_of_gt h_one_v
      have hlog_two_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      field_simp [hv_ne, h_one_v_ne, hlog_two_ne]; ring
    · intro v hv
      have hv_pos : 0 < v := lt_trans hvb_pos hv.1
      have hv_lt_one : v < 1 := lt_trans hv.2 hva_lt
      have hnum : 0 < ((2 : ℝ) * v) / (1 - v ^ 2) - Real.log ((1 + v) / (1 - v)) :=
        sub_pos.mpr (log_one_add_div_one_sub_lt_two_div hv_pos hv_lt_one)
      have hlog_two : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      exact div_pos hnum (by positivity)
  exact le_of_lt (heta_mono ⟨le_rfl, le_of_lt hv_lt⟩ ⟨le_of_lt hv_lt, le_rfl⟩ hv_lt)

/-- **Classical Commuting CQ-Channel Barrier (`arXiv:2608.09347`, Section 1.1 Footnote 3)**. -/
theorem commuting_cq_holevo_ge_eliasBassalygoRate {Idx : Type} [Fintype Idx]
    (a b : Idx → ℝ) {δ : ℝ}
    (ha : ∀ i : Idx, 0 ≤ a i) (hb : ∀ i : Idx, 0 ≤ b i)
    (htra : (∑ i : Idx, a i) = 1) (htrb : (∑ i : Idx, b i) = 1)
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ))
    (hpe : (∑ i : Idx, if a i + b i = 0 then 0 else (a i * b i) / (a i + b i)) ≤ δ) :
    eliasBassalygoRate δ ≤
      1 - ∑ i : Idx,
        (if a i + b i = 0 then 0 else ((a i + b i) / (2 : ℝ)) * binaryEntropy (b i / (a i + b i))) := by
  unfold eliasBassalygoRate
  rw [sub_le_sub_iff_left]
  let w : Idx → ℝ := fun i => (a i + b i) / (2 : ℝ)
  let t : Idx → ℝ := fun i =>
    if a i + b i = 0 then 0 else ((2 : ℝ) * a i * b i) / (a i + b i) ^ 2
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset Idx), 0 ≤ w i := by
    intro i _; dsimp [w]; linarith [ha i, hb i]
  have hw_sum : (∑ i : Idx, w i) = 1 := by
    dsimp [w]
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib, htra, htrb]
    norm_num
  have ht_mem : ∀ i ∈ (Finset.univ : Finset Idx),
      t i ∈ Icc (0 : ℝ) ((1 : ℝ) / (2 : ℝ)) := by
    intro i _
    dsimp [t]
    by_cases hw_zero : a i + b i = 0
    · simp [hw_zero]
    · simp only [hw_zero, ↓reduceIte]
      have hw_pos : 0 < a i + b i := lt_of_le_of_ne (add_nonneg (ha i) (hb i)) (Ne.symm hw_zero)
      refine ⟨div_nonneg (mul_nonneg (mul_nonneg two_pos.le (ha i)) (hb i))
        (sq_nonneg _), ?_⟩
      rw [div_le_div_iff₀ (sq_pos_of_pos hw_pos) (by norm_num)]
      nlinarith [sq_nonneg (a i - b i)]
  have hjensen := concaveOn_classicalErrorEntropy.le_map_sum hw_nonneg hw_sum ht_mem
  simp only [smul_eq_mul] at hjensen
  have hsum_wt : (∑ i : Idx, w i * t i) =
      ∑ i : Idx, (if a i + b i = 0 then 0 else (a i * b i) / (a i + b i)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [w, t]
    by_cases hw_zero : a i + b i = 0
    · simp [hw_zero]
    · simp only [hw_zero, ↓reduceIte]
      field_simp [hw_zero]
  have hsum_ent : (∑ i : Idx, w i * classicalErrorEntropy (t i)) =
      ∑ i : Idx,
        (if a i + b i = 0 then 0 else ((a i + b i) / (2 : ℝ)) * binaryEntropy (b i / (a i + b i))) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [w, t]
    by_cases hw_zero : a i + b i = 0
    · simp [hw_zero]
    · simp only [hw_zero, ↓reduceIte]
      congr 1
      have hw_pos : 0 < a i + b i := lt_of_le_of_ne (add_nonneg (ha i) (hb i)) (Ne.symm hw_zero)
      set q := b i / (a i + b i)
      have ht_eq : ((2 : ℝ) * a i * b i) / (a i + b i) ^ 2 = (2 : ℝ) * q * (1 - q) := by
        dsimp [q]; field_simp [hw_zero]; ring
      rw [ht_eq, classicalErrorEntropy_eq_binaryEntropy q]
  rw [← hsum_ent]
  rw [hsum_wt] at hjensen
  have hpe_nonneg : 0 ≤ ∑ i : Idx, (if a i + b i = 0 then 0 else (a i * b i) / (a i + b i)) := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    by_cases hw_zero : a i + b i = 0
    · simp [hw_zero]
    · simp only [hw_zero, ↓reduceIte]
      have hw_pos : 0 < a i + b i := lt_of_le_of_ne (add_nonneg (ha i) (hb i)) (Ne.symm hw_zero)
      exact div_nonneg (mul_nonneg (ha i) (hb i)) (le_of_lt hw_pos)
  have hmono := strictMonoOn_classicalErrorEntropy.monotoneOn
    ⟨hpe_nonneg, le_trans hpe (le_of_lt hδ_lt)⟩ ⟨le_of_lt hδ_pos, le_of_lt hδ_lt⟩ hpe
  exact le_trans hjensen hmono

end TruthMines.BinaryCodeRateBounds
