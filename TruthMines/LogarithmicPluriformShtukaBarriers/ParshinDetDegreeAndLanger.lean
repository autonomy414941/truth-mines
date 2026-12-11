import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.NumberField.ProductFormula

/-!
# Parshin Determinant Degree, Special-Linear Wedge Norms, and Langer's Orbifold Function

In `BogomolovMiyaokaYau.lean`, Alpöge replaces Arakelov Green functions on an arithmetic surface
by an intrinsic Narasimhan–Simha $L^{2/m}$ determinant functional on global $m$-pluriforms:
* `wedgeNorm a σ m s t = ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, integral(γ k)^(m/2)`
* `detDegree = log (wedgeIndex (𝓞 E) ξ) - ∑ σ : E →+* ℂ, log (wedgeNorm a σ m s t)`
* `κ = detDegree(m = 2) / [E : F] - detDegree(m = 1) / [E : F]`
* `rho g s = if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1)^2 / (3 * s)`.

This module establishes the unconditional structural theorems governing these objects:
1. **Hadamard inequality and exact special-linear attainment at $m = 1$**: for every positive-definite
   Hermitian Gram matrix $G \in M_n(\mathbb{C})$ ($n \ge 1$) and weight $a \ge 0$, the special-linear
   infimum `slWedgeNorm a G` equals the classical Faltings–Parshin Gram factor
   $a^{n/2} \sqrt{\mathrm{re}(\det G)}$, and equality is attained by an explicit unitary-rescaled
   frame $\gamma \in \mathrm{SL}_n(\mathbb{C})$.
2. **Archimedean weight-$1$ $\mathrm{GL}_n(\mathbb{C})$ covariance, number-field norm-product cancellation, and fixed-index measure scaling**:
   for any $2/m$-homogeneous functional $I(z \cdot c) = \|z\|^{2/m} I(c)$, transforming the frame by
   $T \in \mathrm{GL}_n(\mathbb{C})$ scales the $m$-pluriform `generalWedgeNorm` by $\|\det T\|^1$
   (*independent of $m$*), while scaling the measure by $a > 0$ scales it by $a^{n m / 2}$. Over any
   number field $E$, `log_abs_norm_sub_sum_embeddings_log_eq_zero` cancels $\log |N_{E/\mathbb{Q}}(\delta)|$
   against $\sum_{\sigma : E \to+* \mathbb{C}} \log \|\sigma \delta\|$ for $\delta \in E^\times$, and
   `parshinDetDegree_measure_scaling` establishes the fixed-index measure-scaling shift
   $[E : \mathbb{Q}] \frac{n m}{2} \log a$ holding a real index term `idx` fixed on both sides
   (identifying $|N_{E/\mathbb{Q}}(\det T)|$ with the change in the finite lattice index `wedgeIndex`
   between two frames is not formalized in this module).
3. **Langer's variational orbifold BMY identity**: for $g \ge 1$ and $s > 0$,
   $\min_{\alpha \in [0, 1]} ((2g - 2)\alpha + 3(1 - \alpha)^2 s) = \mathrm{langerRho}(g, s)
   \le \min(2g - 2, 3s)$, and $s \mapsto \mathrm{langerRho}(g, s)$ is monotone nondecreasing on
   $(0, \infty)$.
-/

set_option autoImplicit false

namespace TruthMines.LogarithmicPluriformShtukaBarriers

open Matrix Unitary Complex BigOperators
open scoped ComplexOrder

/-! ## 1. Hadamard's inequality for positive-definite Hermitian matrices -/

private theorem conjTranspose_mul_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M C : Matrix ι ι ℂ} (hM : M.PosDef) (hC : IsUnit C.det) :
    (Cᴴ * M * C).PosDef := by
  refine hM.conjTranspose_mul_mul_same ?_
  intro x y hxy
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det C).mpr hC
  have hinv := congrArg (fun v => (((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) *ᵥ v)) hxy
  simpa [← hu, Matrix.mulVec_mulVec] using hinv

private theorem conjTranspose_mul_mul_transpose_diag {n : ℕ}
    (G C : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    (Cᴴ * G * C) k k = star (Cᵀ k) ⬝ᵥ (G *ᵥ (Cᵀ k)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Diagonal entries of a positive-definite complex matrix have strictly positive real part
and zero imaginary part. -/
theorem posDef_diag_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosDef) (k : ι) :
    0 < (M k k).re ∧ ((M k k).re : ℂ) = M k k := by
  have he : (Pi.single k (1 : ℂ) : ι → ℂ) ≠ 0 := by
    intro h
    have := congrFun h k
    simp at this
  have hpos := hM.re_dotProduct_pos he
  have hdot : star (Pi.single k (1 : ℂ) : ι → ℂ) ⬝ᵥ (M *ᵥ Pi.single k (1 : ℂ)) = M k k := by
    simp [Matrix.mulVec_single]
  rw [hdot] at hpos
  have hconj : star (M k k) = M k k := by
    have := congrFun (congrFun hM.isHermitian.eq k) k
    simpa [Matrix.conjTranspose_apply] using this
  have him : (M k k).im = 0 := Complex.conj_eq_iff_im.mp hconj
  refine ⟨hpos, ?_⟩
  apply Complex.ext <;> simp [him]

/-- Hadamard's determinant inequality for positive-definite Hermitian complex matrices, proved via
diagonal normalization, the spectral theorem, and weighted AM–GM. -/
theorem posDef_re_det_le_prod_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosDef) :
    0 < (M.det).re ∧ (M.det).re ≤ ∏ k : ι, (M k k).re := by
  have hdet_eq : M.det = ↑(∏ i : ι, hM.isHermitian.eigenvalues i) := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    push_cast
    rfl
  have hdet_pos : 0 < (M.det).re := by
    rw [hdet_eq, Complex.ofReal_re]
    exact Finset.prod_pos fun i _ => hM.eigenvalues_pos i
  refine ⟨hdet_pos, ?_⟩
  by_cases hne : Nonempty ι
  · have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr hne
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_pos)
    let d : ι → ℝ := fun k => (Real.sqrt (M k k).re)⁻¹
    let D : Matrix ι ι ℂ := Matrix.diagonal fun k => (d k : ℂ)
    have hd_pos : ∀ k, 0 < d k := fun k =>
      inv_pos.mpr (Real.sqrt_pos.mpr (posDef_diag_re_pos hM k).1)
    have hD_det : D.det = ↑(∏ k : ι, d k) := by
      rw [Matrix.det_diagonal]
      push_cast
      rfl
    have hD_unit : IsUnit D.det := by
      rw [isUnit_iff_ne_zero, hD_det, Complex.ofReal_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => ne_of_gt (hd_pos k)
    have hD_herm : Dᴴ = D := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, hij, Ne.symm hij]
    have hN : (Dᴴ * M * D).PosDef := conjTranspose_mul_posDef hM hD_unit
    let N := Dᴴ * M * D
    have hN_diag : ∀ k : ι, N k k = 1 := fun k => by
      have hk := posDef_diag_re_pos hM k
      have h1 : N k k = (d k : ℂ) * M k k * (d k : ℂ) := by
        simp [N, hD_herm, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [h1, ← hk.2]
      have hsq : d k * (M k k).re * d k = 1 := by
        dsimp [d]
        have hsqrt_ne : Real.sqrt (M k k).re ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk.1)
        calc
          (Real.sqrt (M k k).re)⁻¹ * (M k k).re * (Real.sqrt (M k k).re)⁻¹
              = (Real.sqrt (M k k).re * Real.sqrt (M k k).re) *
                  ((Real.sqrt (M k k).re)⁻¹ * (Real.sqrt (M k k).re)⁻¹) := by
                rw [Real.mul_self_sqrt (le_of_lt hk.1)]
                ring
          _ = 1 := by
                rw [← mul_inv, mul_inv_cancel₀ (mul_ne_zero hsqrt_ne hsqrt_ne)]
      exact_mod_cast hsq
    have hN_trace : N.trace = (Fintype.card ι : ℂ) := by
      simp [Matrix.trace, Matrix.diag, hN_diag]
    have hN_trace_eig : N.trace = ↑(∑ i : ι, hN.isHermitian.eigenvalues i) := by
      have hspec := hN.isHermitian.spectral_theorem
      have htr : N.trace =
          (Matrix.diagonal (RCLike.ofReal ∘ hN.isHermitian.eigenvalues : ι → ℂ)).trace := by
        dsimp [N]
        conv_lhs => rw [hspec]
        rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          Unitary.coe_star_mul_self, Matrix.one_mul]
        rfl
      rw [htr, Matrix.trace_diagonal]
      push_cast
      rfl
    have hsum_eig : ∑ i : ι, hN.isHermitian.eigenvalues i = Fintype.card ι := by
      have := hN_trace.symm.trans hN_trace_eig
      exact_mod_cast this.symm
    let w : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i := fun _ _ => by positivity
    have hw_sum : ∑ i ∈ (Finset.univ : Finset ι), w i = 1 := by
      simp [w, hcard_ne]
    have hz_nonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ hN.isHermitian.eigenvalues i :=
      fun i _ => le_of_lt (hN.eigenvalues_pos i)
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w hN.isHermitian.eigenvalues
      hw_nonneg hw_sum hz_nonneg
    have hrhs : ∑ i ∈ (Finset.univ : Finset ι), w i * hN.isHermitian.eigenvalues i = 1 := by
      have : ∑ i ∈ (Finset.univ : Finset ι), w i * hN.isHermitian.eigenvalues i =
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, hN.isHermitian.eigenvalues i := by
        simp [w, Finset.mul_sum]
      rw [this, hsum_eig, inv_mul_cancel₀ hcard_ne]
    have hlhs : ∏ i ∈ (Finset.univ : Finset ι), hN.isHermitian.eigenvalues i ^ w i =
        (∏ i : ι, hN.isHermitian.eigenvalues i) ^ ((Fintype.card ι : ℝ)⁻¹) := by
      dsimp only [w]
      exact Real.finsetProd_rpow Finset.univ hN.isHermitian.eigenvalues hz_nonneg _
    rw [hrhs, hlhs] at hamgm
    have hprod_nonneg : 0 ≤ ∏ i : ι, hN.isHermitian.eigenvalues i :=
      Finset.prod_nonneg hz_nonneg
    have hprod_le_one : ∏ i : ι, hN.isHermitian.eigenvalues i ≤ 1 := by
      have hpow := pow_le_one₀ (Real.rpow_nonneg hprod_nonneg _) hamgm (n := Fintype.card ι)
      rwa [← Real.rpow_natCast, Real.rpow_inv_rpow hprod_nonneg hcard_ne] at hpow
    have hN_det_re : (N.det).re = ∏ i : ι, hN.isHermitian.eigenvalues i := by
      have h1 : N.det = ↑(∏ i : ι, hN.isHermitian.eigenvalues i) := by
        rw [hN.isHermitian.det_eq_prod_eigenvalues]
        push_cast
        rfl
      rw [h1, Complex.ofReal_re]
    have hN_det_expand : (N.det).re = (M.det).re * (∏ k : ι, (M k k).re)⁻¹ := by
      have h1 : N.det = M.det * ↑((∏ k : ι, d k) ^ 2) := by
        dsimp [N]
        rw [hD_herm, Matrix.det_mul, Matrix.det_mul, hD_det]
        push_cast
        ring
      have hdsq : (∏ k : ι, d k) ^ 2 = (∏ k : ι, (M k k).re)⁻¹ := by
        rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp [d]
        rw [inv_pow, Real.sq_sqrt (le_of_lt (posDef_diag_re_pos hM k).1)]
      rw [h1, hdsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hprod_diag_pos : 0 < ∏ k : ι, (M k k).re :=
      Finset.prod_pos fun k _ => (posDef_diag_re_pos hM k).1
    rw [← hN_det_re, hN_det_expand] at hprod_le_one
    simpa using (mul_inv_le_iff₀ hprod_diag_pos).mp hprod_le_one
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp

/-! ## 2. Exact identity for Alpöge's special-linear `wedgeNorm` at $m = 1$ -/

/-- The $m = 1$ ($L^2$) curve integral evaluated on a complex combination `c` with Gram matrix `G`
and measure scaling `a`. -/
noncomputable def quadIntegral {n : ℕ} (a : ℝ) (G : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) : ℝ :=
  a * (star c ⬝ᵥ (G *ᵥ c)).re

/-- One factor-product `∏ k, integral(γ k)^(1/2)` inside `BogomolovMiyaokaYau.wedgeNorm` at $m = 1$. -/
noncomputable def slWedgeProduct {n : ℕ} (a : ℝ) (G γ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∏ k : Fin n, Real.sqrt (quadIntegral a G (γ k))

/-- Special-linear infimum `⨅ (γ : SL_n(ℂ)), ∏ k, integral(γ k)^(1/2)` matching `wedgeNorm` at $m = 1$. -/
noncomputable def slWedgeNorm {n : ℕ} (a : ℝ) (G : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ γ : Matrix (Fin n) (Fin n) ℂ, γ.det = 1 ∧ x = slWedgeProduct a G γ}

/-- Every special-linear frame `γ` (`det γ = 1`) satisfies the Gram determinant lower bound
`a^(n/2) * √(det G) ≤ slWedgeProduct a G γ`. -/
theorem slWedgeProduct_ge {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {G γ : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) (hγ : γ.det = 1) :
    a ^ ((n : ℝ) / 2) * Real.sqrt (G.det).re ≤ slWedgeProduct a G γ := by
  let C : Matrix (Fin n) (Fin n) ℂ := γᵀ
  have hC_det : C.det = 1 := by rw [Matrix.det_transpose, hγ]
  have hC_unit : IsUnit C.det := by simp [hC_det]
  have hM : (Cᴴ * G * C).PosDef := conjTranspose_mul_posDef hG hC_unit
  let M := Cᴴ * G * C
  have hM_det : M.det = G.det := by
    dsimp [M]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hC_det, star_one, one_mul, mul_one]
  have hM_diag : ∀ k : Fin n, (M k k).re = (star (γ k) ⬝ᵥ (G *ᵥ γ k)).re := fun k => by
    have h1 : M k k = star (γ k) ⬝ᵥ (G *ᵥ γ k) := by
      simpa [M, C] using conjTranspose_mul_mul_transpose_diag G C k
    rw [h1]
  have hhad := (posDef_re_det_le_prod_diag hM).2
  rw [hM_det] at hhad
  have hprod_sqrt :
      slWedgeProduct a G γ = Real.sqrt (a ^ n * ∏ k : Fin n, (M k k).re) := by
    unfold slWedgeProduct quadIntegral
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ a * (M k k).re := fun k _ =>
      mul_nonneg ha (le_of_lt (posDef_diag_re_pos hM k).1)
    have h1 : (∏ k : Fin n, Real.sqrt (a * (star (γ k) ⬝ᵥ (G *ᵥ γ k)).re)) =
        ∏ k : Fin n, Real.sqrt (a * (M k k).re) := by
      refine Finset.prod_congr rfl fun k _ => by rw [hM_diag]
    rw [h1, ← Real.sqrt_prod _ hnonneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hprod_sqrt, Real.sqrt_mul (pow_nonneg ha n)]
  have han : Real.sqrt (a ^ n) = a ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
    ring_nf
  rw [han]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhad) (Real.rpow_nonneg ha _)

/-- For `n ≥ 1` and `G.PosDef`, an explicit unitary-rescaled special-linear frame `γ` (`det γ = 1`)
attains `slWedgeProduct a G γ = a^(n/2) * √(det G)`. -/
theorem exists_sl_frame_eq {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a)
    {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    ∃ γ : Matrix (Fin n) (Fin n) ℂ,
      γ.det = 1 ∧ slWedgeProduct a G γ = a ^ ((n : ℝ) / 2) * Real.sqrt (G.det).re := by
  let U : Matrix (Fin n) (Fin n) ℂ := (hG.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
  have hU_det_norm : star U.det * U.det = 1 := by
    have := congrArg Matrix.det hU_mul
    rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
  have hU_det_ne : U.det ≠ 0 := fun h => by simp [h] at hU_det_norm
  let eig : Fin n → ℝ := hG.isHermitian.eigenvalues
  have heig_pos : ∀ k, 0 < eig k := hG.eigenvalues_pos
  have hdetG : (G.det).re = ∏ k : Fin n, eig k := by
    have h1 : G.det = ↑(∏ k : Fin n, eig k) := by
      rw [hG.isHermitian.det_eq_prod_eigenvalues]
      push_cast
      rfl
    rw [h1, Complex.ofReal_re]
  have hdetG_pos : 0 < (G.det).re := by
    rw [hdetG]
    exact Finset.prod_pos fun k _ => heig_pos k
  let μ : ℝ := ((G.det).re) ^ ((2 * (n : ℝ))⁻¹)
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos hdetG_pos _
  let s : Fin n → ℝ := fun k => μ / Real.sqrt (eig k)
  let S : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k => (s k : ℂ)
  have hS_det : S.det = 1 := by
    rw [Matrix.det_diagonal]
    have hprod : ∏ k : Fin n, s k = 1 := by
      dsimp [s]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
      have hmu_pow : μ ^ n = Real.sqrt (G.det).re := by
        dsimp [μ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdetG_pos), Real.sqrt_eq_rpow]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
        field_simp [hn_ne]
      have hden : ∏ k : Fin n, Real.sqrt (eig k) = Real.sqrt (G.det).re := by
        rw [hdetG, Real.sqrt_prod _ (fun k _ => le_of_lt (heig_pos k))]
      rw [hmu_pow, hden, div_self (ne_of_gt (Real.sqrt_pos.mpr hdetG_pos))]
    have : (∏ k : Fin n, (s k : ℂ)) = ↑(∏ k : Fin n, s k) := by push_cast; rfl
    rw [this, hprod, Complex.ofReal_one]
  let i₀ : Fin n := ⟨0, hn⟩
  let p : Fin n → ℂ := Function.update (fun _ => (1 : ℂ)) i₀ (U.det)⁻¹
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal p
  have hP_det : P.det = (U.det)⁻¹ := by
    rw [Matrix.det_diagonal]
    rw [Finset.prod_eq_single i₀]
    · simp [p]
    · intro b _ hb; simp [p, hb]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hP_unit : Pᴴ * P = 1 := by
    have hP_conj : Pᴴ = Matrix.diagonal (fun i => star (p i)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [P]
      · simp [P, hij, Ne.symm hij]
    rw [hP_conj]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [P, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      by_cases hi : i = i₀
      · subst hi
        simp only [p, Function.update_self, star_inv₀]
        rw [← mul_inv, hU_det_norm, inv_one]
      · simp [p, hi]
    · simp [P, hij]
  let C : Matrix (Fin n) (Fin n) ℂ := U * S * P
  let γ : Matrix (Fin n) (Fin n) ℂ := Cᵀ
  have hγ_det : γ.det = 1 := by
    dsimp [γ, C]
    rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul, hS_det, hP_det, mul_one,
      mul_inv_cancel₀ hU_det_ne]
  have hCG : Cᴴ * G * C = ((μ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have hspec : G = U * Matrix.diagonal (fun k => (eig k : ℂ)) * Uᴴ := by
      simpa [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hG.isHermitian.spectral_theorem
    have hS_herm : Sᴴ = S := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [S]
      · simp [S, hij, Ne.symm hij]
    have hS_diag : S * Matrix.diagonal (fun k => (eig k : ℂ)) * S =
        ((μ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [S, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        have hsq : s i * eig i * s i = μ ^ 2 := by
          dsimp [s]
          have he_ne : eig i ≠ 0 := ne_of_gt (heig_pos i)
          calc
            (μ / Real.sqrt (eig i)) * eig i * (μ / Real.sqrt (eig i))
                = μ ^ 2 * (eig i / (Real.sqrt (eig i) * Real.sqrt (eig i))) := by ring
            _ = μ ^ 2 := by
                  rw [Real.mul_self_sqrt (le_of_lt (heig_pos i)), div_self he_ne, mul_one]
        exact_mod_cast hsq
      · simp [S, hij]
    calc
      Cᴴ * G * C
          = Pᴴ * Sᴴ * Uᴴ * (U * Matrix.diagonal (fun k => (eig k : ℂ)) * Uᴴ) * (U * S * P) := by
            rw [hspec]
            simp [C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Pᴴ * (S * Matrix.diagonal (fun k => (eig k : ℂ)) * S) * P := by
            have h1 : Uᴴ * (U * Matrix.diagonal (fun k => (eig k : ℂ)) * Uᴴ) * (U * S * P) =
                Matrix.diagonal (fun k => (eig k : ℂ)) * S * P := by
              calc
                Uᴴ * (U * Matrix.diagonal (fun k => (eig k : ℂ)) * Uᴴ) * (U * S * P)
                    = (Uᴴ * U) * Matrix.diagonal (fun k => (eig k : ℂ)) * (Uᴴ * U) * S * P := by
                      simp only [Matrix.mul_assoc]
                _ = Matrix.diagonal (fun k => (eig k : ℂ)) * S * P := by
                      simp [hU_mul]
            rw [hS_herm]
            calc
              Pᴴ * S * Uᴴ * (U * Matrix.diagonal (fun k => (eig k : ℂ)) * Uᴴ) * (U * S * P)
                  = Pᴴ * S * (Uᴴ * (U * Matrix.diagonal (fun k => (eig k : ℂ)) * Uᴴ) * (U * S * P)) := by
                    simp only [Matrix.mul_assoc]
              _ = Pᴴ * (S * Matrix.diagonal (fun k => (eig k : ℂ)) * S) * P := by
                    rw [h1]
                    simp only [Matrix.mul_assoc]
      _ = ((μ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
            rw [hS_diag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP_unit]
  refine ⟨γ, hγ_det, ?_⟩
  have hrow : ∀ k : Fin n, (star (γ k) ⬝ᵥ (G *ᵥ γ k)).re = μ ^ 2 := fun k => by
    have h1 : (Cᴴ * G * C) k k = star (γ k) ⬝ᵥ (G *ᵥ γ k) :=
      conjTranspose_mul_mul_transpose_diag G C k
    rw [← h1, hCG, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
  unfold slWedgeProduct quadIntegral
  simp_rw [hrow]
  rw [Finset.prod_const, Finset.card_fin]
  have hfactor : Real.sqrt (a * μ ^ 2) ^ n = a ^ ((n : ℝ) / 2) * Real.sqrt (G.det).re := by
    rw [Real.sqrt_mul ha, Real.sqrt_sq (le_of_lt hμ_pos), mul_pow]
    have han : Real.sqrt a ^ n = a ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
      ring_nf
    have hmun : μ ^ n = Real.sqrt (G.det).re := by
      dsimp [μ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdetG_pos), Real.sqrt_eq_rpow]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      field_simp [hn_ne]
    rw [han, hmun]
  exact hfactor

/-- Unconditional exact formula for Alpöge's special-linear `wedgeNorm` at $m = 1$:
`slWedgeNorm a G = a^(n/2) * √(det G)` for every positive-definite Hermitian matrix `G` (`n ≥ 1`). -/
theorem slWedgeNorm_eq {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a)
    {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    slWedgeNorm a G = a ^ ((n : ℝ) / 2) * Real.sqrt (G.det).re := by
  unfold slWedgeNorm
  obtain ⟨γ₀, hγ₀_det, hγ₀_eq⟩ := exists_sl_frame_eq hn ha hG
  apply le_antisymm
  · refine csInf_le ⟨a ^ ((n : ℝ) / 2) * Real.sqrt (G.det).re, ?_⟩ ⟨γ₀, hγ₀_det, hγ₀_eq.symm⟩
    rintro _ ⟨γ, hdet, rfl⟩
    exact slWedgeProduct_ge ha hG hdet
  · refine le_csInf ⟨slWedgeProduct a G γ₀, γ₀, hγ₀_det, rfl⟩ ?_
    rintro _ ⟨γ, hdet, rfl⟩
    exact slWedgeProduct_ge ha hG hdet

/-! ## 3. General-$m$ $L^{2/m}$ `wedgeNorm` archimedean covariance, norm cancellation, and fixed-index scaling -/

/-- General $m$-pluriform wedge factor `∏ k, I(γ k)^(m/2)` matching `BogomolovMiyaokaYau.wedgeNorm`. -/
noncomputable def generalWedgeFactor {n : ℕ} (m : ℕ)
    (I : (Fin n → ℂ) → ℝ) (γ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∏ k : Fin n, (I (γ k)) ^ ((m : ℝ) / 2)

/-- General $m$-pluriform special-linear wedge norm `⨅ (γ : SL_n(ℂ)), ∏ k, I(γ k)^(m/2)`. -/
noncomputable def generalWedgeNorm {n : ℕ} (m : ℕ) (I : (Fin n → ℂ) → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ γ : Matrix (Fin n) (Fin n) ℂ, γ.det = 1 ∧ x = generalWedgeFactor m I γ}

/-- Measure-scaling law for `generalWedgeNorm`: scaling `I` by `a ≥ 0` multiplies
`generalWedgeNorm` by `a^(n * m / 2)`. -/
theorem generalWedgeNorm_scale_measure {n : ℕ} (hn : 0 < n) (m : ℕ)
    (I : (Fin n → ℂ) → ℝ) (hI : ∀ c, 0 ≤ I c) {a : ℝ} (ha : 0 ≤ a) :
    generalWedgeNorm m (fun c => a * I c) = a ^ ((n : ℝ) * (m : ℝ) / 2) * generalWedgeNorm m I := by
  have hfactor : ∀ γ : Matrix (Fin n) (Fin n) ℂ,
      generalWedgeFactor m (fun c => a * I c) γ =
        a ^ ((n : ℝ) * (m : ℝ) / 2) * generalWedgeFactor m I γ := fun γ => by
    unfold generalWedgeFactor
    have hmul : ∀ k : Fin n, (a * I (γ k)) ^ ((m : ℝ) / 2) =
        a ^ ((m : ℝ) / 2) * (I (γ k)) ^ ((m : ℝ) / 2) := fun k =>
      Real.mul_rpow ha (hI (γ k))
    simp_rw [hmul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      ← Real.rpow_natCast (a ^ ((m : ℝ) / 2)), ← Real.rpow_mul (by positivity : 0 ≤ a)]
    ring_nf
  unfold generalWedgeNorm
  let S : Set ℝ := {x : ℝ | ∃ γ : Matrix (Fin n) (Fin n) ℂ, γ.det = 1 ∧ x = generalWedgeFactor m I γ}
  have hS_ne : S.Nonempty := ⟨generalWedgeFactor m I 1, 1, Matrix.det_one, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro _ ⟨γ, _, rfl⟩
    exact Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hI (γ k)) _⟩
  have hset : {x : ℝ | ∃ γ : Matrix (Fin n) (Fin n) ℂ, γ.det = 1 ∧
      x = generalWedgeFactor m (fun c => a * I c) γ} =
      (fun x => a ^ ((n : ℝ) * (m : ℝ) / 2) * x) '' S := by
    ext y
    constructor
    · rintro ⟨γ, hdet, rfl⟩
      exact ⟨generalWedgeFactor m I γ, ⟨γ, hdet, rfl⟩, (hfactor γ).symm⟩
    · rintro ⟨_, ⟨γ, hdet, rfl⟩, rfl⟩
      exact ⟨γ, hdet, (hfactor γ).symm⟩
  have _ := hn
  rw [hset]
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hm0 : m = 0
    · subst hm0
      simp [S, generalWedgeFactor]
    · have hexp_pos : 0 < (n : ℝ) * (m : ℝ) / 2 := by
        have : 0 < m := Nat.pos_of_ne_zero hm0
        positivity
      rw [Real.zero_rpow (ne_of_gt hexp_pos)]
      have h0img : ((fun x : ℝ => (0 : ℝ) * x) '' S) = {0} := by
        ext y
        simp [hS_ne]
      rw [h0img, csInf_singleton, zero_mul]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hc_pos : 0 < a ^ ((n : ℝ) * (m : ℝ) / 2) := Real.rpow_pos_of_pos ha_pos _
    have hc_nonneg : 0 ≤ a ^ ((n : ℝ) * (m : ℝ) / 2) := le_of_lt hc_pos
    have himg_bdd : BddBelow ((fun x => a ^ ((n : ℝ) * (m : ℝ) / 2) * x) '' S) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, ⟨γ, _, rfl⟩, rfl⟩
      exact mul_nonneg hc_nonneg (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hI (γ k)) _)
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hS_ne
        (lt_add_of_pos_right (sInf S) (div_pos hε hc_pos))
      have hmem : a ^ ((n : ℝ) * (m : ℝ) / 2) * x ∈
          (fun x => a ^ ((n : ℝ) * (m : ℝ) / 2) * x) '' S := ⟨x, hxS, rfl⟩
      calc
        sInf ((fun x => a ^ ((n : ℝ) * (m : ℝ) / 2) * x) '' S)
            ≤ a ^ ((n : ℝ) * (m : ℝ) / 2) * x := csInf_le himg_bdd hmem
        _ ≤ a ^ ((n : ℝ) * (m : ℝ) / 2) * (sInf S + ε / a ^ ((n : ℝ) * (m : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (le_of_lt hxlt) hc_nonneg
        _ = a ^ ((n : ℝ) * (m : ℝ) / 2) * sInf S + ε := by
              rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hc_pos)]
    · refine le_csInf (hS_ne.image _) ?_
      rintro _ ⟨x, hxS, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hS_bdd hxS) hc_nonneg

private theorem exists_pow_eq_complex {n : ℕ} (hn : 0 < n) (w : ℂ) :
    ∃ z : ℂ, z ^ n = w := by
  by_cases hw : w = 0
  · subst hw
    exact ⟨0, zero_pow (Nat.pos_iff_ne_zero.mp hn)⟩
  · let p : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C w
    have hdeg : 0 < p.degree := by
      rw [Polynomial.degree_X_pow_sub_C hn w]
      exact_mod_cast hn
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (ne_of_gt hdeg)
    refine ⟨z, ?_⟩
    have : z ^ n - w = 0 := by simpa [p] using hz
    exact sub_eq_zero.mp this

/-- **Weight-$1$ $\mathrm{GL}_n(\mathbb{C})$ transition theorem for arbitrary $m \ge 1$**:
if $I$ is $2/m$-homogeneous ($I(z \cdot c) = \|z\|^{2/m} I(c)$), then transforming the section
basis by $T \in \mathrm{GL}_n(\mathbb{C})$ ($c \mapsto T^{\mathsf{T}} c$, i.e. $\gamma \mapsto \gamma T$)
scales `generalWedgeNorm m` by $\|\det T\|^1$, *independent of $m$*. -/
theorem generalWedgeNorm_comp_matrix {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (I : (Fin n → ℂ) → ℝ) (hI_nonneg : ∀ c, 0 ≤ I c)
    (hI_homog : ∀ (z : ℂ) (c : Fin n → ℂ), I (z • c) = ‖z‖ ^ (2 / (m : ℝ)) * I c)
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.det ≠ 0) :
    generalWedgeNorm m (fun c => I (Tᵀ *ᵥ c)) = ‖T.det‖ * generalWedgeNorm m I := by
  obtain ⟨z, hz⟩ := exists_pow_eq_complex hn T.det
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.pos_iff_ne_zero.mp hn)] at hz
    exact hT hz.symm
  have hz_norm : ‖z‖ ^ n = ‖T.det‖ := by
    rw [← norm_pow, hz]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  let A : Matrix (Fin n) (Fin n) ℂ := z⁻¹ • T
  have hA_det : A.det = 1 := by
    dsimp [A]
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hz, inv_mul_cancel₀ hT]
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by simp [hA_det])
  obtain ⟨uA, huA⟩ := hA_unit
  have hfactor : ∀ γ : Matrix (Fin n) (Fin n) ℂ,
      generalWedgeFactor m (fun c => I (Tᵀ *ᵥ c)) γ =
        ‖T.det‖ * generalWedgeFactor m I (γ * A) := fun γ => by
    unfold generalWedgeFactor
    have hrow : ∀ k : Fin n, Tᵀ *ᵥ (γ k) = z • ((γ * A) k) := fun k => by
      ext j
      simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply,
        Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        T i j * γ k i = T i j * γ k i * (z * z⁻¹) := by
          rw [mul_inv_cancel₀ hz_ne, mul_one]
        _ = z * (γ k i * (z⁻¹ * T i j)) := by ring
    have hterm : ∀ k : Fin n,
        (I (Tᵀ *ᵥ γ k)) ^ ((m : ℝ) / 2) = ‖z‖ * (I ((γ * A) k)) ^ ((m : ℝ) / 2) := fun k => by
      rw [hrow k, hI_homog z ((γ * A) k),
        Real.mul_rpow (Real.rpow_nonneg (norm_nonneg z) _) (hI_nonneg _),
        ← Real.rpow_mul (norm_nonneg z)]
      have hexp : 2 / (m : ℝ) * ((m : ℝ) / 2) = 1 := by field_simp [hm_ne]
      rw [hexp, Real.rpow_one]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hz_norm]
  unfold generalWedgeNorm
  let S : Set ℝ := {x : ℝ | ∃ γ : Matrix (Fin n) (Fin n) ℂ, γ.det = 1 ∧ x = generalWedgeFactor m I γ}
  have hset : {x : ℝ | ∃ γ : Matrix (Fin n) (Fin n) ℂ, γ.det = 1 ∧
      x = generalWedgeFactor m (fun c => I (Tᵀ *ᵥ c)) γ} =
      (fun x => ‖T.det‖ * x) '' S := by
    ext y
    constructor
    · rintro ⟨γ, hdet, rfl⟩
      refine ⟨generalWedgeFactor m I (γ * A), ⟨γ * A, ?_, rfl⟩, (hfactor γ).symm⟩
      rw [Matrix.det_mul, hdet, hA_det, mul_one]
    · rintro ⟨_, ⟨γ', hdet', rfl⟩, rfl⟩
      let Ainv : Matrix (Fin n) (Fin n) ℂ := ((uA⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)
      let γ : Matrix (Fin n) (Fin n) ℂ := γ' * Ainv
      have hγA : γ * A = γ' := by
        dsimp [γ, Ainv]
        rw [← huA, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      have hγ_det : γ.det = 1 := by
        have := congrArg Matrix.det hγA
        rwa [Matrix.det_mul, hA_det, mul_one, hdet'] at this
      exact ⟨γ, hγ_det, by rw [hfactor γ, hγA]⟩
  rw [hset]
  have hS_ne : S.Nonempty := ⟨generalWedgeFactor m I 1, 1, Matrix.det_one, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro _ ⟨γ, _, rfl⟩
    exact Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hI_nonneg (γ k)) _⟩
  have hc_pos : 0 < ‖T.det‖ := norm_pos_iff.mpr hT
  have hc_nonneg : 0 ≤ ‖T.det‖ := le_of_lt hc_pos
  have himg_bdd : BddBelow ((fun x => ‖T.det‖ * x) '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, ⟨γ, _, rfl⟩, rfl⟩
    exact mul_nonneg hc_nonneg (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (hI_nonneg (γ k)) _)
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right (sInf S) (div_pos hε hc_pos))
    have hmem : ‖T.det‖ * x ∈ (fun x => ‖T.det‖ * x) '' S := ⟨x, hxS, rfl⟩
    calc
      sInf ((fun x => ‖T.det‖ * x) '' S)
          ≤ ‖T.det‖ * x := csInf_le himg_bdd hmem
      _ ≤ ‖T.det‖ * (sInf S + ε / ‖T.det‖) :=
            mul_le_mul_of_nonneg_left (le_of_lt hxlt) hc_nonneg
      _ = ‖T.det‖ * sInf S + ε := by
            rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hc_pos)]
  · refine le_csInf (hS_ne.image _) ?_
    rintro _ ⟨x, hxS, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hS_bdd hxS) hc_nonneg

/-- Product of `‖σ x‖` over all complex embeddings `σ : E →+* ℂ` equals `|Algebra.norm ℚ x|`. -/
theorem prod_complex_embeddings_norm_eq_abs_norm
    {E : Type*} [Field E] [NumberField E] (x : E) :
    (∏ σ : E →+* ℂ, ‖σ x‖) = |(Algebra.norm ℚ x : ℝ)| := by
  have h := congrArg (fun z : ℂ => ‖z‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
  rw [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Complex.norm_ratCast] at h
  rw [h, norm_prod]
  exact Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ)
    (fun σ : E →+* ℂ => ‖σ x‖) (fun φ : E →ₐ[ℚ] ℂ => ‖φ x‖)
    (fun σ => by simp [RingHom.equivRatAlgHom_apply])

/-- Number-field norm-product cancellation over complex embeddings: for every nonzero `δ ∈ E`,
`log |N_{E/ℚ}(δ)|` cancels the sum of archimedean embedding logarithms `∑ σ : E →+* ℂ, log ‖σ δ‖`
(this module does not formalize the separate finite lattice-index comparison for `wedgeIndex`). -/
theorem log_abs_norm_sub_sum_embeddings_log_eq_zero
    {E : Type*} [Field E] [NumberField E] {δ : E} (hδ : δ ≠ 0) :
    Real.log |(Algebra.norm ℚ δ : ℝ)| - ∑ σ : E →+* ℂ, Real.log ‖σ δ‖ = 0 := by
  rw [← prod_complex_embeddings_norm_eq_abs_norm δ,
    Real.log_prod (fun σ _ => norm_ne_zero_iff.mpr (map_ne_zero_of_ne_zero σ hδ)), sub_self]
where
  map_ne_zero_of_ne_zero (σ : E →+* ℂ) {x : E} (hx : x ≠ 0) : σ x ≠ 0 :=
    fun h => hx ((RingHom.injective σ) (by simpa using h))

/-- Fixed-index measure-scaling identity (`BogomolovMiyaokaYau.lean` line 209, with a fixed real
index term `idx` on both sides): scaling positive archimedean factors `w₁ σ > 0` by `a^(n * m / 2)`
across all `σ : E →+* ℂ` shifts `log idx - ∑ σ, log (w σ)` by `[E : ℚ] * (n * m / 2 * log a)`. -/
theorem parshinDetDegree_measure_scaling
    {E : Type*} [Field E] [NumberField E] (n m : ℕ)
    (idx : ℝ) (w₁ : (E →+* ℂ) → ℝ) (hw₁ : ∀ σ, 0 < w₁ σ) {a : ℝ} (ha : 0 < a) :
    (Real.log idx - ∑ σ : E →+* ℂ, Real.log (w₁ σ)) =
      (Real.log idx - ∑ σ : E →+* ℂ, Real.log (a ^ ((n : ℝ) * (m : ℝ) / 2) * w₁ σ)) +
        (Module.finrank ℚ E : ℝ) * ((n : ℝ) * (m : ℝ) / 2 * Real.log a) := by
  have hlog : ∀ σ : E →+* ℂ,
      Real.log (a ^ ((n : ℝ) * (m : ℝ) / 2) * w₁ σ) =
        ((n : ℝ) * (m : ℝ) / 2 * Real.log a) + Real.log (w₁ σ) := fun σ => by
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos ha _)) (ne_of_gt (hw₁ σ)),
      Real.log_rpow ha]
  simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    NumberField.Embeddings.card E ℂ, nsmul_eq_mul]
  ring

/-! ## 4. Langer's orbifold BMY piecewise function `rho` (`BogomolovMiyaokaYau.lean` line 245) -/

/-- Alpöge's piecewise orbifold node function `rho g s` from `BogomolovMiyaokaYau.lean` line 245. -/
noncomputable def langerRho (g : ℕ) (s : ℝ) : ℝ :=
  if 3 * s ≤ (g : ℝ) - 1 then 3 * s else 2 * (g : ℝ) - 2 - ((g : ℝ) - 1) ^ 2 / (3 * s)

/-- Langer's 2001 variational quadratic family `Q_{g, s}(α) = (2g - 2)α + 3(1 - α)^2 s`. -/
noncomputable def langerQuadratic (g : ℕ) (s α : ℝ) : ℝ :=
  (2 * (g : ℝ) - 2) * α + 3 * (1 - α) ^ 2 * s

/-- For `g ≥ 1`, `s > 0`, and every `α ∈ [0, 1]`, `langerRho g s ≤ langerQuadratic g s α`. -/
theorem langerRho_le_langerQuadratic {g : ℕ} (hg : 1 ≤ g) {s α : ℝ}
    (hs : 0 < s) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    langerRho g s ≤ langerQuadratic g s α := by
  unfold langerRho langerQuadratic
  split_ifs with hcase
  · have hdiff :
        (2 * (g : ℝ) - 2) * α + 3 * (1 - α) ^ 2 * s - 3 * s =
          α * (2 * ((g : ℝ) - 1 - 3 * s) + 3 * s * α) := by ring
    have hnonneg : 0 ≤ α * (2 * ((g : ℝ) - 1 - 3 * s) + 3 * s * α) := by
      refine mul_nonneg hα.1 ?_
      have h1 : 0 ≤ (g : ℝ) - 1 - 3 * s := sub_nonneg.mpr hcase
      have h2 : 0 ≤ 3 * s * α := mul_nonneg (by positivity) hα.1
      linarith
    linarith
  · have hlt : (g : ℝ) - 1 < 3 * s := lt_of_not_ge hcase
    have hs3 : (3 * s : ℝ) ≠ 0 := ne_of_gt (by positivity)
    have hdiff :
        (2 * (g : ℝ) - 2) * α + 3 * (1 - α) ^ 2 * s -
          (2 * (g : ℝ) - 2 - ((g : ℝ) - 1) ^ 2 / (3 * s)) =
          3 * s * ((1 - α) - ((g : ℝ) - 1) / (3 * s)) ^ 2 := by
      field_simp [hs3]
      ring
    have hnonneg : 0 ≤ 3 * s * ((1 - α) - ((g : ℝ) - 1) / (3 * s)) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have _ := hg
    have _ := hlt
    linarith

/-- For `g ≥ 1` and `s > 0`, there exists `α ∈ [0, 1]` attaining `langerQuadratic g s α = langerRho g s`. -/
theorem exists_mem_Icc_langerQuadratic_eq_langerRho {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (hs : 0 < s) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, langerQuadratic g s α = langerRho g s := by
  unfold langerRho langerQuadratic
  have hg1 : 0 ≤ (g : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr hg
    linarith
  split_ifs with hcase
  · refine ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
    ring
  · have hlt : (g : ℝ) - 1 < 3 * s := lt_of_not_ge hcase
    let α₀ : ℝ := 1 - ((g : ℝ) - 1) / (3 * s)
    have hα₀_ge : 0 ≤ α₀ := by
      dsimp [α₀]
      have hdiv : ((g : ℝ) - 1) / (3 * s) ≤ 1 := (div_le_one (by positivity)).mpr (le_of_lt hlt)
      linarith
    have hα₀_le : α₀ ≤ 1 := by
      dsimp [α₀]
      have hdiv : 0 ≤ ((g : ℝ) - 1) / (3 * s) := div_nonneg hg1 (by positivity)
      linarith
    refine ⟨α₀, ⟨hα₀_ge, hα₀_le⟩, ?_⟩
    dsimp [α₀]
    have hs3 : (3 * s : ℝ) ≠ 0 := ne_of_gt (by positivity)
    field_simp [hs3]
    ring

/-- Variational formula for Alpöge's `rho`:
`sInf {Q_{g, s}(α) | α ∈ [0, 1]} = langerRho g s`. -/
theorem sInf_langerQuadratic_eq_langerRho {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (hs : 0 < s) :
    sInf (langerQuadratic g s '' Set.Icc (0 : ℝ) 1) = langerRho g s := by
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := exists_mem_Icc_langerQuadratic_eq_langerRho hg hs
  apply le_antisymm
  · refine csInf_le ⟨langerRho g s, ?_⟩ ⟨α₀, hα₀_mem, hα₀_eq⟩
    rintro _ ⟨α, hα, rfl⟩
    exact langerRho_le_langerQuadratic hg hs hα
  · refine le_csInf ⟨langerQuadratic g s α₀, α₀, hα₀_mem, rfl⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    exact langerRho_le_langerQuadratic hg hs hα

/-- `langerRho g s ≤ min (2g - 2) (3s)`: Alpöge's local bad-fibre slope improves simultaneously on
the uniform $(2g - 2)$ bound (`α = 1`) and the linear node bound $3s$ (`α = 0`). -/
theorem langerRho_le_min {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (hs : 0 < s) :
    langerRho g s ≤ min (2 * (g : ℝ) - 2) (3 * s) := by
  refine le_min ?_ ?_
  · calc
      langerRho g s ≤ langerQuadratic g s 1 :=
        langerRho_le_langerQuadratic hg hs ⟨zero_le_one, le_refl 1⟩
      _ = 2 * (g : ℝ) - 2 := by unfold langerQuadratic; ring
  · calc
      langerRho g s ≤ langerQuadratic g s 0 :=
        langerRho_le_langerQuadratic hg hs ⟨le_refl 0, zero_le_one⟩
      _ = 3 * s := by unfold langerQuadratic; ring

/-- `s ↦ langerRho g s` is monotone nondecreasing on `(0, ∞)`. -/
theorem langerRho_monoOn {g : ℕ} (hg : 1 ≤ g) :
    MonotoneOn (langerRho g) (Set.Ioi (0 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [Set.mem_Ioi] at hs₁ hs₂
  rw [← sInf_langerQuadratic_eq_langerRho hg hs₁, ← sInf_langerQuadratic_eq_langerRho hg hs₂]
  obtain ⟨α₂, hα₂_mem, _⟩ := exists_mem_Icc_langerQuadratic_eq_langerRho hg hs₂
  refine le_csInf ⟨langerQuadratic g s₂ α₂, α₂, hα₂_mem, rfl⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  calc
    sInf (langerQuadratic g s₁ '' Set.Icc (0 : ℝ) 1)
        ≤ langerQuadratic g s₁ α :=
          csInf_le ⟨langerRho g s₁, by rintro _ ⟨β, hβ, rfl⟩; exact langerRho_le_langerQuadratic hg hs₁ hβ⟩
            ⟨α, hα, rfl⟩
    _ ≤ langerQuadratic g s₂ α := by
          unfold langerQuadratic
          have hsq : 0 ≤ 3 * (1 - α) ^ 2 := by positivity
          nlinarith

end TruthMines.LogarithmicPluriformShtukaBarriers
