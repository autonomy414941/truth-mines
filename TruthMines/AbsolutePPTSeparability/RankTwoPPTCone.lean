import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import TruthMines.AbsolutePPTSeparability.Defs
import TruthMines.AbsolutePPTSeparability.OrthogonalRowBessel

/-!
# Universal Rank-Two Operator Perturbation PPT Cone Theorem

Proves that across **every** bipartite dimension `m ⊗ n` (`1 ≤ m`) and for all parameters
`0 ≤ δ ≤ b` and vectors `ψ, φ : Fin m × Fin n → ℂ` of Euclidean norm at most `1`, the rank-two
perturbation of the bipartite identity
`(b : ℂ) • 1 + (2 * Real.sqrt (b * δ) : ℂ) • projVec ψ - (b - δ : ℂ) • projVec φ`
has positive semidefinite partial transpose (`twoRankPerturbation_isPPT`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- **Universal Rank-Two Perturbation PPT Cone Theorem**:
for any `1 ≤ m`, `0 ≤ δ ≤ b`, and any vectors `ψ, φ : Fin m × Fin n → ℂ` with Euclidean norm at
most `1`, `(b : ℂ) • 1 + (2 * Real.sqrt (b * δ) : ℂ) • projVec ψ - (b - δ : ℂ) • projVec φ`
has positive semidefinite partial transpose. -/
theorem twoRankPerturbation_isPPT {m n : ℕ} (hm : 1 ≤ m)
    {b δ : ℝ} (hδ : 0 ≤ δ) (hδb : δ ≤ b)
    {ψ φ : Fin m × Fin n → ℂ}
    (hψ : (∑ p : Fin m × Fin n, Complex.normSq (ψ p)) ≤ 1)
    (hφ : (∑ p : Fin m × Fin n, Complex.normSq (φ p)) ≤ 1) :
    IsPPT ((b : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) +
      (2 * Real.sqrt (b * δ) : ℂ) • projVec ψ -
      (b - δ : ℂ) • projVec φ) := by
  have hb : 0 ≤ b := le_trans hδ hδb
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold IsPPT
  rw [partialTransposeB_sub, partialTransposeB_add, partialTransposeB_smul,
    partialTransposeB_smul, partialTransposeB_smul]
  have hPT_one : partialTransposeB (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) = 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
      simp [partialTransposeB, Matrix.one_apply, Prod.mk.injEq, hi, hj, eq_comm]
  rw [hPT_one]
  have hPT_herm : ∀ v : Fin m × Fin n → ℂ, (partialTransposeB (projVec v)).IsHermitian := by
    intro v
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [partialTransposeB_apply, projVec_apply, Matrix.conjTranspose_apply,
      star_mul, star_star]
  have h2sqrt : ((2 * Real.sqrt (b * δ) : ℝ) : ℂ) = (2 : ℂ) * (Real.sqrt (b * δ) : ℂ) := by
    push_cast; rfl
  have hbd_sub : ((b - δ : ℝ) : ℂ) = (b : ℂ) - (δ : ℂ) := by push_cast; rfl
  have hmat_herm : ((b : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) +
      (2 * Real.sqrt (b * δ) : ℂ) • partialTransposeB (projVec ψ) -
      (b - δ : ℂ) • partialTransposeB (projVec φ)).IsHermitian := by
    rw [← h2sqrt, ← hbd_sub]
    exact ((isHermitian_ofReal_smul b Matrix.isHermitian_one).add
      (isHermitian_ofReal_smul (2 * Real.sqrt (b * δ)) (hPT_herm ψ))).sub
      (isHermitian_ofReal_smul (b - δ) (hPT_herm φ))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hmat_herm, fun η => ?_⟩
  let Ytilde : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => star (η (i, j))
  let HY : Matrix (Fin m) (Fin m) ℂ := Ytilde * Ytildeᴴ
  let hHY : HY.IsHermitian := (mul_conjTranspose_posSemidef Ytilde).1
  let UL : Matrix (Fin m) (Fin m) ℂ := (hHY.eigenvectorUnitary : Matrix _ _ ℂ)
  let d : Fin m → ℝ := hHY.eigenvalues
  have hUL_mem : UL ∈ Matrix.unitaryGroup (Fin m) ℂ := hHY.eigenvectorUnitary.2
  have hUL_inv : ULᴴ * UL = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hUL_mem)
  have hUL_inv' : UL * ULᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hUL_mem)
  have hHY_spec : HY = UL * Matrix.diagonal (fun q => (d q : ℂ)) * ULᴴ := by
    simpa [UL, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hHY.spectral_theorem
  let Yhat : Matrix (Fin m) (Fin n) ℂ := ULᴴ * Ytilde
  have horth : Yhat * Yhatᴴ = Matrix.diagonal (fun q => (d q : ℂ)) := by
    calc Yhat * Yhatᴴ = ULᴴ * HY * UL := by
          simp only [Yhat, HY, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (ULᴴ * UL) * Matrix.diagonal (fun q => (d q : ℂ)) * (ULᴴ * UL) := by
          rw [hHY_spec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun q => (d q : ℂ)) := by
          rw [hUL_inv, Matrix.one_mul, Matrix.mul_one]
  have hd_nn : ∀ q : Fin m, 0 ≤ d q := by
    intro q
    have hdiag := congrFun (congrFun horth q) q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at hdiag
    have hre := congrArg Complex.re hdiag
    have hsum : (∑ j : Fin n, Complex.normSq (Yhat q j)) = d q := by
      simpa [Complex.mul_conj] using hre
    rw [← hsum]
    exact Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  let S : ℝ := ∑ p : Fin m × Fin n, Complex.normSq (η p)
  have hsum_d : (∑ q : Fin m, d q) = S := by
    have htr : (Matrix.diagonal (fun q => (d q : ℂ))).trace = HY.trace := by
      calc (Matrix.diagonal (fun q => (d q : ℂ))).trace
          = ((ULᴴ * HY) * UL).trace := by
              rw [← horth]; simp [Yhat, HY, Matrix.mul_assoc]
        _ = (UL * (ULᴴ * HY)).trace := Matrix.trace_mul_comm _ _
        _ = ((UL * ULᴴ) * HY).trace := by rw [Matrix.mul_assoc]
        _ = HY.trace := by rw [hUL_inv', Matrix.one_mul]
    have hre := congrArg Complex.re htr
    have hLHS : (Matrix.diagonal (fun q => (d q : ℂ))).trace.re = ∑ q : Fin m, d q := by
      simp [Matrix.trace, Matrix.diag]
    have hRHS : HY.trace.re = S := by
      simp only [HY, Ytilde, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, star_star, S, Fintype.sum_prod_type]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    linarith
  obtain ⟨qStar, _, hqStar_max⟩ :=
    Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  let M : ℝ := d qStar
  have hM_max : ∀ r : Fin m, d r ≤ M := fun r => hqStar_max r (Finset.mem_univ r)
  have hM_nn : 0 ≤ M := hd_nn qStar
  have hSM_nn : 0 ≤ S - M := by
    have : M ≤ ∑ r : Fin m, d r :=
      Finset.single_le_sum (fun r _ => hd_nn r) (Finset.mem_univ qStar)
    linarith [hsum_d]
  have hPT_bounds : ∀ v : Fin m × Fin n → ℂ,
      (∑ p : Fin m × Fin n, Complex.normSq (v p)) ≤ 1 →
      (star η ⬝ᵥ (partialTransposeB (projVec v)).mulVec η).im = 0 ∧
      (star η ⬝ᵥ (partialTransposeB (projVec v)).mulVec η).re ≤ M ∧
      -Real.sqrt (M * (S - M)) ≤
        (star η ⬝ᵥ (partialTransposeB (projVec v)).mulVec η).re := by
    intro v hv_le
    let V : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => v (i, j)
    let Vhat : Matrix (Fin m) (Fin n) ℂ := ULᵀ * V
    let Z : Matrix (Fin m) (Fin m) ℂ := V * Ytildeᴴ
    let Zhat : Matrix (Fin m) (Fin m) ℂ := Vhat * Yhatᴴ
    have hUL_map : UL.map star * ULᵀ = 1 := by
      have h : (UL * ULᴴ).map star = (1 : Matrix (Fin m) (Fin m) ℂ).map star := by rw [hUL_inv']
      rw [map_star_mul] at h
      have hT : (ULᴴ).map star = ULᵀ := by ext a c; simp
      have h1 : (1 : Matrix (Fin m) (Fin m) ℂ).map star = 1 := by
        ext a c; by_cases hac : a = c <;> simp [Matrix.one_apply, hac]
      rwa [hT, h1] at h
    have hUL_conj_map : (ULᴴ).map star * UL.map star = 1 := by
      rw [← map_star_mul, hUL_inv]
      ext a c
      by_cases hac : a = c <;> simp [Matrix.one_apply, hac]
    have hZ_rel : Z = UL.map star * Zhat * ULᴴ := by
      calc Z = (UL.map star * ULᵀ) * V * Ytildeᴴ := by rw [hUL_map, Matrix.one_mul]
        _ = UL.map star * Vhat * ((UL * ULᴴ) * Ytilde)ᴴ := by
              rw [hUL_inv', Matrix.one_mul]; simp only [Vhat, Matrix.mul_assoc]
        _ = UL.map star * Zhat * ULᴴ := by
              simp only [Zhat, Yhat, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hquad_Z : star η ⬝ᵥ (partialTransposeB (projVec v)).mulVec η =
        ((Zhat.map star) * Zhat).trace := by
      trans ((Z.map star) * Z).trace
      · simp only [dotProduct, Matrix.mulVec, partialTransposeB_apply, projVec_apply,
          Pi.star_apply, Matrix.trace, Matrix.diag, Z, V, Ytilde, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.of_apply,
          star_sum, star_mul, star_star]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
            (t := (Finset.univ : Finset (Fin m)))]
        refine Finset.sum_congr rfl fun a _ => ?_
        trans ∑ b₁ : Fin n, ∑ c : Fin m, ∑ b₂ : Fin n,
          star (η (a, b₁)) * (v (a, b₂) * star (v (c, b₁))) * η (c, b₂)
        · refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b₂ _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
      · have hZmap : Z.map star = UL * Zhat.map star * (ULᴴ).map star := by
          rw [hZ_rel, map_star_mul, map_star_mul]
          have hUL_ss : (UL.map star).map star = UL := by ext a c; simp
          rw [hUL_ss]
        calc ((Z.map star) * Z).trace
            = ((UL * Zhat.map star * (ULᴴ).map star) * (UL.map star * Zhat * ULᴴ)).trace := by
                rw [← hZmap, ← hZ_rel]
          _ = ((UL * (Zhat.map star * (((ULᴴ).map star * UL.map star) * Zhat))) * ULᴴ).trace := by
                simp only [Matrix.mul_assoc]
          _ = ((UL * (Zhat.map star * Zhat)) * ULᴴ).trace := by
                rw [hUL_conj_map, Matrix.one_mul]
          _ = (ULᴴ * (UL * (Zhat.map star * Zhat))).trace := Matrix.trace_mul_comm _ _
          _ = ((ULᴴ * UL) * (Zhat.map star * Zhat)).trace := by rw [Matrix.mul_assoc]
          _ = ((Zhat.map star) * Zhat).trace := by rw [hUL_inv, Matrix.one_mul]
    have him0 : (star η ⬝ᵥ (partialTransposeB (projVec v)).mulVec η).im = 0 := by
      rw [hquad_Z]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Complex.im_sum]
      let g : Fin m → Fin m → ℝ := fun q p => (star (Zhat q p) * Zhat p q).im
      have hskew : ∀ q p : Fin m, g q p + g p q = 0 := fun q p => by
        dsimp [g]
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have hswap : (∑ q : Fin m, ∑ p : Fin m, g q p) = ∑ q : Fin m, ∑ p : Fin m, g p q :=
        Finset.sum_comm
      have hsum0 : (∑ q : Fin m, ∑ p : Fin m, g q p) + (∑ q : Fin m, ∑ p : Fin m, g p q) = 0 := by
        simp_rw [← Finset.sum_add_distrib, hskew, Finset.sum_const_zero]
      change (∑ q : Fin m, ∑ p : Fin m, g q p) = 0
      linarith
    let β : Fin m → Fin m → ℝ := fun p q =>
      (if d q = 0 then (0 : ℝ) else (d q)⁻¹) * Complex.normSq (Zhat p q)
    have hβ_nn : ∀ p q : Fin m, 0 ≤ β p q := fun p q => by
      dsimp [β]
      split_ifs with hq
      · norm_num
      · exact mul_nonneg (inv_nonneg.mpr (hd_nn q)) (Complex.normSq_nonneg _)
    have hdβ : ∀ p q : Fin m, Complex.normSq (Zhat p q) = d q * β p q := by
      intro p q
      dsimp [β]
      by_cases hq : d q = 0
      · have h0 := (normSq_sum_le_of_orthogonal_rows Yhat d horth (fun j => Vhat p j)).1 q hq
        simpa [Zhat, Matrix.mul_apply, Matrix.conjTranspose_apply, hq] using h0
      · simp only [hq, ↓reduceIte, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    have hVhat_norm : (∑ p : Fin m, ∑ j : Fin n, Complex.normSq (Vhat p j)) =
        ∑ r : Fin m × Fin n, Complex.normSq (v r) := by
      have htr : (Vhatᴴ * Vhat).trace = (Vᴴ * V).trace := by
        have hULT_eq : (ULᵀ)ᴴ = UL.map star := by ext a c; rfl
        calc (Vhatᴴ * Vhat).trace
            = (Vᴴ * ((ULᵀ)ᴴ * ULᵀ) * V).trace := by
                simp only [Vhat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (Vᴴ * V).trace := by rw [hULT_eq, hUL_map, Matrix.mul_one]
      have hre := congrArg Complex.re htr
      have hL1 : (Vhatᴴ * Vhat).trace.re =
          ∑ p : Fin m, ∑ j : Fin n, Complex.normSq (Vhat p j) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have hR1 : (Vᴴ * V).trace.re = ∑ r : Fin m × Fin n, Complex.normSq (v r) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          V, Matrix.of_apply, Complex.re_sum, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      linarith
    have hβ_sum_le : (∑ p : Fin m, ∑ q : Fin m, β p q) ≤ 1 := by
      calc (∑ p : Fin m, ∑ q : Fin m, β p q)
          ≤ ∑ p : Fin m, ∑ j : Fin n, Complex.normSq (Vhat p j) :=
            Finset.sum_le_sum fun p _ =>
              (normSq_sum_le_of_orthogonal_rows Yhat d horth (fun j => Vhat p j)).2
        _ = ∑ r : Fin m × Fin n, Complex.normSq (v r) := hVhat_norm
        _ ≤ 1 := hv_le
    have hre_form : (star η ⬝ᵥ (partialTransposeB (projVec v)).mulVec η).re =
        ∑ q : Fin m, ∑ p : Fin m, (star (Zhat q p) * Zhat p q).re := by
      rw [hquad_Z]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Complex.re_sum]
    have hupper : (star η ⬝ᵥ (partialTransposeB (projVec v)).mulVec η).re ≤ M := by
      rw [hre_form]
      have hpair_le : ∀ q p : Fin m, (star (Zhat q p) * Zhat p q).re ≤
          (Complex.normSq (Zhat q p) + Complex.normSq (Zhat p q)) / 2 := fun q p => by
        simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
          Complex.conj_im]
        nlinarith [sq_nonneg ((Zhat q p).re - (Zhat p q).re),
          sq_nonneg ((Zhat q p).im - (Zhat p q).im)]
      calc (∑ q : Fin m, ∑ p : Fin m, (star (Zhat q p) * Zhat p q).re)
          ≤ ∑ q : Fin m, ∑ p : Fin m,
              (Complex.normSq (Zhat q p) + Complex.normSq (Zhat p q)) / 2 :=
            Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ => hpair_le q p
        _ = ∑ p : Fin m, ∑ q : Fin m, d q * β p q := by
            have h1 : (∑ q : Fin m, ∑ p : Fin m,
                (Complex.normSq (Zhat q p) + Complex.normSq (Zhat p q)) / 2) =
              ((∑ q : Fin m, ∑ p : Fin m, Complex.normSq (Zhat q p)) +
               (∑ q : Fin m, ∑ p : Fin m, Complex.normSq (Zhat p q))) / 2 := by
              simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
            rw [h1, Finset.sum_comm (f := fun q p => Complex.normSq (Zhat p q))]
            have h2 : ((∑ q : Fin m, ∑ p : Fin m, Complex.normSq (Zhat q p)) +
                (∑ p : Fin m, ∑ q : Fin m, Complex.normSq (Zhat p q))) / 2 =
                ∑ p : Fin m, ∑ q : Fin m, Complex.normSq (Zhat p q) := by ring
            rw [h2]
            exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hdβ p q
        _ ≤ M * (∑ p : Fin m, ∑ q : Fin m, β p q) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun p _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hM_max q) (hβ_nn p q)
        _ ≤ M := by nlinarith
    have hlower : -Real.sqrt (M * (S - M)) ≤
        (star η ⬝ᵥ (partialTransposeB (projVec v)).mulVec η).re := by
      rw [hre_form]
      let K : ℝ := Real.sqrt (M * (S - M))
      have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
      have hK_sq : K ^ 2 = M * (S - M) := Real.sq_sqrt (mul_nonneg hM_nn hSM_nn)
      have hpair_ge : ∀ q p : Fin m,
          -(K * ((β q p + β p q) / 2)) ≤ (star (Zhat q p) * Zhat p q).re := by
        intro q p
        by_cases hqp : q = p
        · subst hqp
          have hdiag_nn : 0 ≤ (star (Zhat q q) * Zhat q q).re := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
            exact Complex.normSq_nonneg _
          have h1 : 0 ≤ K * ((β q q + β q q) / 2) :=
            mul_nonneg hK_nn (by linarith [hβ_nn q q])
          linarith
        · have hlagrange : ((star (Zhat q p) * Zhat p q).re) ^ 2 ≤
              Complex.normSq (Zhat q p) * Complex.normSq (Zhat p q) := by
            simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
              Complex.conj_im]
            nlinarith [sq_nonneg ((Zhat q p).re * (Zhat p q).im - (Zhat q p).im * (Zhat p q).re)]
          have hdpq : d p * d q ≤ K ^ 2 := by
            rw [hK_sq]
            exact distinct_eigenvalue_mul_le d hd_nn hsum_d rfl hM_max (Ne.symm hqp)
          have hsq_le : ((star (Zhat q p) * Zhat p q).re) ^ 2 ≤
              (K * ((β q p + β p q) / 2)) ^ 2 := by
            calc ((star (Zhat q p) * Zhat p q).re) ^ 2
                ≤ (d p * β q p) * (d q * β p q) := by rw [← hdβ q p, ← hdβ p q]; exact hlagrange
              _ = (d p * d q) * (β q p * β p q) := by ring
              _ ≤ K ^ 2 * (β q p * β p q) :=
                  mul_le_mul_of_nonneg_right hdpq (mul_nonneg (hβ_nn q p) (hβ_nn p q))
              _ ≤ K ^ 2 * ((β q p + β p q) / 2) ^ 2 :=
                  mul_le_mul_of_nonneg_left
                    (by nlinarith [sq_nonneg (β q p - β p q)]) (sq_nonneg K)
              _ = (K * ((β q p + β p q) / 2)) ^ 2 := by ring
          have habs := sq_le_sq.mp hsq_le
          have hRHS_nn : 0 ≤ K * ((β q p + β p q) / 2) :=
            mul_nonneg hK_nn (by linarith [hβ_nn q p, hβ_nn p q])
          rw [abs_of_nonneg hRHS_nn] at habs
          exact (abs_le.mp habs).1
      calc -K ≤ -K * (∑ p : Fin m, ∑ q : Fin m, β p q) := by nlinarith
        _ = ∑ q : Fin m, ∑ p : Fin m, -(K * ((β q p + β p q) / 2)) := by
            have hsym_β : (∑ q : Fin m, ∑ p : Fin m, (β q p + β p q) / 2) =
                ∑ p : Fin m, ∑ q : Fin m, β p q := by
              have h1 : (∑ q : Fin m, ∑ p : Fin m, (β q p + β p q) / 2) =
                  ((∑ q : Fin m, ∑ p : Fin m, β q p) +
                   (∑ q : Fin m, ∑ p : Fin m, β p q)) / 2 := by
                simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
              rw [h1, Finset.sum_comm (f := fun q p => β p q)]
              ring
            rw [← hsym_β]
            simp only [Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
        _ ≤ ∑ q : Fin m, ∑ p : Fin m, (star (Zhat q p) * Zhat p q).re :=
            Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ => hpair_ge q p
    exact ⟨him0, hupper, hlower⟩
  rcases hPT_bounds ψ hψ with ⟨hψ_im, _, hψ_lo⟩
  rcases hPT_bounds φ hφ with ⟨hφ_im, hφ_hi, _⟩
  have hone_eval : star η ⬝ᵥ (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ).mulVec η =
      (S : ℂ) := by
    simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, S, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have htotal_split :
      star η ⬝ᵥ (((b : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) +
        (2 * Real.sqrt (b * δ) : ℂ) • partialTransposeB (projVec ψ) -
        (b - δ : ℂ) • partialTransposeB (projVec φ)).mulVec η) =
      (b : ℂ) * (star η ⬝ᵥ (1 : Matrix _ _ ℂ).mulVec η) +
        (2 * Real.sqrt (b * δ) : ℂ) * (star η ⬝ᵥ (partialTransposeB (projVec ψ)).mulVec η) -
        (b - δ : ℂ) * (star η ⬝ᵥ (partialTransposeB (projVec φ)).mulVec η) := by
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [htotal_split, hone_eval, Complex.le_def]
  simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.sub_im, Complex.add_im, Complex.mul_im,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, hψ_im, hφ_im, mul_zero, zero_mul, sub_zero, add_zero]
  refine ⟨?_, trivial⟩
  have hsqrt_prod :
      Real.sqrt (b * δ) * Real.sqrt (M * (S - M)) =
        Real.sqrt (b * (S - M)) * Real.sqrt (δ * M) := by
    rw [← Real.sqrt_mul (mul_nonneg hb hδ), ← Real.sqrt_mul (mul_nonneg hb hSM_nn)]
    congr 1; ring
  have hsq : 0 ≤ (Real.sqrt (b * (S - M)) - Real.sqrt (δ * M)) ^ 2 := sq_nonneg _
  have hsq_exp : (Real.sqrt (b * (S - M)) - Real.sqrt (δ * M)) ^ 2 =
      b * (S - M) - 2 * (Real.sqrt (b * (S - M)) * Real.sqrt (δ * M)) + δ * M := by
    have h1 : Real.sqrt (b * (S - M)) ^ 2 = b * (S - M) := Real.sq_sqrt (mul_nonneg hb hSM_nn)
    have h2 : Real.sqrt (δ * M) ^ 2 = δ * M := Real.sq_sqrt (mul_nonneg hδ hM_nn)
    linarith [show (Real.sqrt (b * (S - M)) - Real.sqrt (δ * M)) ^ 2 =
      Real.sqrt (b * (S - M)) ^ 2 - 2 * (Real.sqrt (b * (S - M)) * Real.sqrt (δ * M)) +
        Real.sqrt (δ * M) ^ 2 by ring]
  have hc1 : 0 ≤ 2 * Real.sqrt (b * δ) := by positivity
  have hc2 : 0 ≤ b - δ := sub_nonneg.mpr hδb
  nlinarith

end TruthMines.AbsolutePPTSeparability
