module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Results.CyclicShiftRearrangement.Defs

/-!
# Toeplitz–Hausdorff Convexity, Compactness, Support Equivalence, `D_n` Invariance, and Lipschitz Bound

This module establishes the foundational geometry of the true numerical range
`W(A) = {⟪x, A x⟫_ℂ | ‖x‖ = 1}` on `EuclideanSpace ℂ (Fin n)`:
* Spectral representation of `rayleigh H x` and `supportMax θ A` for Hermitian matrices `H`,
  including `det (x • 1 - H) = ∏ i, (x - μ_i)`.
* **Toeplitz–Hausdorff theorem** (`convex_numericalRange`): `W(A)` is convex in `ℂ` (proved by
  reducing to a `2 × 2` subspace, normalizing to `{0, 1}`, diagonalizing the imaginary Hermitian
  part `Q`, and applying the intermediate value theorem).
* **Compactness** (`isCompact_numericalRange`): `W(A)` is compact (hence closed) in `ℂ`.
* **Support equivalence** (`numericalRange_subset_iff_supportMax_le`): for `n > 0`,
  `W(A) ⊆ W(B) ↔ ∀ θ : ℝ, supportMax θ A ≤ supportMax θ B`, via Hahn–Banach separation.
* **Dihedral invariance** (`numericalRange_dihedral`, `supportMax_dihedral`): every dihedral
  rearrangement `w ∘ P` (`IsDihedralPerm P`) has the exact same numerical range and support.
* **Lipschitz stability** (`abs_shiftSupport_sub_le`): `|λ_θ(w) - λ_θ(v)| ≤ 2 ‖w - v‖_∞`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexConjugate

namespace TruthMines.Results.CyclicShiftRearrangement

/-! ### Spectral representation of Hermitian Rayleigh quotients and `supportMax` -/

lemma rayleigh_hermitian_spectral {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (x : EuclideanSpace ℂ (Fin n)) :
    (rayleigh H x).re =
      ∑ i : Fin n, hH.eigenvalues i * ‖@inner ℂ _ _ (hH.eigenvectorBasis i) x‖ ^ 2 := by
  let b := hH.eigenvectorBasis
  have hx : x = ∑ i : Fin n, (@inner ℂ _ _ (b i) x) • b i := (b.sum_repr' x).symm
  have hmul : ∀ i : Fin n, matApply H (b i) = (hH.eigenvalues i : ℂ) • b i := by
    intro i
    apply WithLp.ofLp_injective 2
    change H.mulVec (b i).ofLp = (hH.eigenvalues i : ℂ) • (b i).ofLp
    rw [hH.mulVec_eigenvectorBasis i]
    rfl
  have hmatApply_linear : matApply H x =
      ∑ i : Fin n, ((hH.eigenvalues i : ℂ) * @inner ℂ _ _ (b i) x) • b i := by
    have hsum : matApply H x = ∑ i : Fin n, (@inner ℂ _ _ (b i) x) • matApply H (b i) := by
      apply WithLp.ofLp_injective 2
      change H.mulVec x.ofLp = (∑ i : Fin n, (@inner ℂ _ _ (b i) x) • matApply H (b i)).ofLp
      conv_lhs => rw [hx]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
      rfl
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmul i, smul_smul, mul_comm]
  have hray : rayleigh H x =
      ∑ i : Fin n, (hH.eigenvalues i : ℂ) * (‖@inner ℂ _ _ (b i) x‖ ^ 2 : ℂ) := by
    unfold rayleigh
    rw [hmatApply_linear, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right]
    have hconj : @inner ℂ _ _ x (b i) = (starRingEnd ℂ) (@inner ℂ _ _ (b i) x) :=
      (inner_conj_symm x (b i)).symm
    rw [hconj]
    have hns : (hH.eigenvalues i : ℂ) * @inner ℂ _ _ (b i) x * (starRingEnd ℂ) (@inner ℂ _ _ (b i) x) =
        (hH.eigenvalues i : ℂ) * (‖@inner ℂ _ _ (b i) x‖ ^ 2 : ℂ) := by
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    exact hns
  rw [hray, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ((hH.eigenvalues i : ℂ) * (‖@inner ℂ _ _ (b i) x‖ ^ 2 : ℂ)) =
      ((hH.eigenvalues i * ‖@inner ℂ _ _ (b i) x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, Complex.ofReal_re]

lemma sum_sq_norm_inner_eigenvectorBasis {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (x : EuclideanSpace ℂ (Fin n)) :
    ∑ i : Fin n, ‖@inner ℂ _ _ (hH.eigenvectorBasis i) x‖ ^ 2 = ‖x‖ ^ 2 := by
  exact hH.eigenvectorBasis.sum_sq_norm_inner_right x

lemma det_sub_hermitian_eq_prod_eigenvalues {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det =
      ∏ i : Fin n, ((x - hH.eigenvalues i : ℝ) : ℂ) := by
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary.1
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * star U := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hfac : (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H =
      U * Matrix.diagonal (fun i ↦ ((x - hH.eigenvalues i : ℝ) : ℂ)) * star U := by
    have hdiag : (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        U * Matrix.diagonal (fun _ : Fin n ↦ (x : ℂ)) * star U := by
      have h1 : Matrix.diagonal (fun _ : Fin n ↦ (x : ℂ)) = (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
    conv_lhs => rw [hdiag, hspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hfac, Matrix.det_mul, Matrix.det_mul, mul_comm (U.det * _), ← mul_assoc,
    ← Matrix.det_mul, Unitary.coe_star_mul_self hH.eigenvectorUnitary, Matrix.det_one, one_mul,
    Matrix.det_diagonal]

lemma supportMax_eq_sup_eigenvalues {n : ℕ} (hn : 0 < n) (θ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    supportMax θ A =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (isHermitian_hermitianPart θ A).eigenvalues := by
  let H := hermitianPart θ A
  have hH : H.IsHermitian := isHermitian_hermitianPart θ A
  let M : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hH.eigenvalues
  have hM_ge : ∀ i : Fin n, hH.eigenvalues i ≤ M := fun i ↦
    Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    hH.eigenvalues
  have hne : ({r : ℝ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ (rayleigh H x).re = r}).Nonempty := by
    refine ⟨(rayleigh H (hH.eigenvectorBasis i₀)).re, hH.eigenvectorBasis i₀, ?_, rfl⟩
    exact hH.eigenvectorBasis.orthonormal.1 i₀
  have hupper : ∀ r ∈ {r : ℝ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ (rayleigh H x).re = r},
      r ≤ M := by
    rintro r ⟨x, hx, rfl⟩
    rw [rayleigh_hermitian_spectral hH x]
    calc ∑ i : Fin n, hH.eigenvalues i * ‖@inner ℂ _ _ (hH.eigenvectorBasis i) x‖ ^ 2
        ≤ ∑ i : Fin n, M * ‖@inner ℂ _ _ (hH.eigenvectorBasis i) x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hM_ge i) (sq_nonneg _)
      _ = M * ∑ i : Fin n, ‖@inner ℂ _ _ (hH.eigenvectorBasis i) x‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = M * ‖x‖ ^ 2 := by rw [sum_sq_norm_inner_eigenvectorBasis hH x]
      _ = M := by rw [hx]; ring
  have hM_mem : M ∈ {r : ℝ | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ (rayleigh H x).re = r} := by
    refine ⟨hH.eigenvectorBasis i₀, hH.eigenvectorBasis.orthonormal.1 i₀, ?_⟩
    rw [rayleigh_hermitian_spectral hH]
    have hdelta : ∀ i : Fin n,
        hH.eigenvalues i * ‖@inner ℂ _ _ (hH.eigenvectorBasis i) (hH.eigenvectorBasis i₀)‖ ^ 2 =
        if i = i₀ then hH.eigenvalues i₀ else 0 := by
      intro i
      rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i₀]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hdelta]
    simp [M, hi₀]
  apply le_antisymm
  · exact csSup_le hne hupper
  · exact le_csSup ⟨M, hupper⟩ hM_mem

lemma rayleigh_hermitianPart_le_supportMax {n : ℕ} (hn : 0 < n) (θ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
    (rayleigh (hermitianPart θ A) x).re ≤ supportMax θ A := by
  let H := hermitianPart θ A
  have hH : H.IsHermitian := isHermitian_hermitianPart θ A
  rw [supportMax_eq_sup_eigenvalues hn θ A, rayleigh_hermitian_spectral hH x]
  let M := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hH.eigenvalues
  calc ∑ i : Fin n, hH.eigenvalues i * ‖@inner ℂ _ _ (hH.eigenvectorBasis i) x‖ ^ 2
      ≤ ∑ i : Fin n, M * ‖@inner ℂ _ _ (hH.eigenvectorBasis i) x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)
    _ = M * ‖x‖ ^ 2 := by rw [← Finset.mul_sum, sum_sq_norm_inner_eigenvectorBasis hH x]
    _ = M := by rw [hx]; ring

lemma supportMax_le_iff {n : ℕ} (hn : 0 < n) (θ : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    supportMax θ A ≤ t ↔
      ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 → (rayleigh (hermitianPart θ A) x).re ≤ t := by
  constructor
  · intro h x hx
    exact (rayleigh_hermitianPart_le_supportMax hn θ A hx).trans h
  · intro hall
    let H := hermitianPart θ A
    have hH : H.IsHermitian := isHermitian_hermitianPart θ A
    rw [supportMax_eq_sup_eigenvalues hn θ A]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      hH.eigenvalues
    change Finset.univ.sup' _ hH.eigenvalues ≤ t
    rw [hi₀]
    have hunit : ‖hH.eigenvectorBasis i₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
    have hval := hall (hH.eigenvectorBasis i₀) hunit
    rw [rayleigh_hermitian_spectral hH] at hval
    have hdelta : ∀ i : Fin n,
        hH.eigenvalues i * ‖@inner ℂ _ _ (hH.eigenvectorBasis i) (hH.eigenvectorBasis i₀)‖ ^ 2 =
        if i = i₀ then hH.eigenvalues i₀ else 0 := by
      intro i
      rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i₀]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hdelta] at hval
    simpa using hval

lemma exists_unit_rayleigh_eq_supportMax {n : ℕ} (hn : 0 < n) (θ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ (rayleigh (hermitianPart θ A) x).re = supportMax θ A := by
  let H := hermitianPart θ A
  have hH : H.IsHermitian := isHermitian_hermitianPart θ A
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    hH.eigenvalues
  refine ⟨hH.eigenvectorBasis i₀, hH.eigenvectorBasis.orthonormal.1 i₀, ?_⟩
  rw [supportMax_eq_sup_eigenvalues hn θ A]
  change (rayleigh H (hH.eigenvectorBasis i₀)).re = Finset.univ.sup' _ hH.eigenvalues
  rw [hi₀, rayleigh_hermitian_spectral hH]
  have hdelta : ∀ i : Fin n,
      hH.eigenvalues i * ‖@inner ℂ _ _ (hH.eigenvectorBasis i) (hH.eigenvectorBasis i₀)‖ ^ 2 =
      if i = i₀ then hH.eigenvalues i₀ else 0 := by
    intro i
    rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i₀]
    split_ifs with h
    · subst h; simp
    · simp
  simp_rw [hdelta]
  simp

/-! ### Toeplitz–Hausdorff Convexity of the True Numerical Range -/

/-- Normalized `2 × 2` core of Toeplitz–Hausdorff: if `M ∈ M₂(ℂ)` has unit vectors `a, b` with
`rayleigh M a = 0` and `rayleigh M b = 1`, then `[0, 1] ⊆ numericalRange M`. -/
private lemma numericalRange_two_contains_unit_interval (M : Matrix (Fin 2) (Fin 2) ℂ)
    {a b : EuclideanSpace ℂ (Fin 2)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hMa : rayleigh M a = 0) (hMb : rayleigh M b = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t : ℂ) ∈ numericalRange M := by
  -- Cartesian decomposition `M = P + I • Q` with `P, Q` Hermitian
  let P : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℂ) • (M + Mᴴ))
  let Q : Matrix (Fin 2) (Fin 2) ℂ := ((-Complex.I / 2 : ℂ) • (M - Mᴴ))
  have hP : P.IsHermitian := by
    unfold Matrix.IsHermitian P
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hhalf, add_comm]
  have hQ : Q.IsHermitian := by
    unfold Matrix.IsHermitian Q
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hc : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by simp
    rw [hc]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hM_decomp : M = P + Complex.I • Q := by
    ext i j
    simp only [P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((M i j - Mᴴ i j) / 2) * hI2
  have hray_decomp : ∀ x : EuclideanSpace ℂ (Fin 2),
      rayleigh M x = ((rayleigh P x).re : ℂ) + Complex.I * ((rayleigh Q x).re : ℂ) := fun x ↦ by
    conv_lhs =>
      rw [hM_decomp, rayleigh_add, rayleigh_smul Complex.I Q,
        rayleigh_hermitian_ofReal hP x, rayleigh_hermitian_ofReal hQ x]
  have hPa : (rayleigh P a).re = 0 := by
    have h := congrArg Complex.re (hray_decomp a)
    rw [hMa] at h; simpa using h.symm
  have hQa : (rayleigh Q a).re = 0 := by
    have h := congrArg Complex.im (hray_decomp a)
    rw [hMa] at h; simpa using h.symm
  have hPb : (rayleigh P b).re = 1 := by
    have h := congrArg Complex.re (hray_decomp b)
    rw [hMb] at h; simpa using h.symm
  have hQb : (rayleigh Q b).re = 0 := by
    have h := congrArg Complex.im (hray_decomp b)
    rw [hMb] at h; simpa using h.symm
  -- Work in the orthonormal eigenbasis `{e₀, e₁}` of `Q` with real eigenvalues `μ₀, μ₁`
  let e := hQ.eigenvectorBasis
  let μ0 : ℝ := hQ.eigenvalues 0
  let μ1 : ℝ := hQ.eigenvalues 1
  have hQ_coords : ∀ x : EuclideanSpace ℂ (Fin 2),
      (rayleigh Q x).re = μ0 * ‖@inner ℂ _ _ (e 0) x‖ ^ 2 + μ1 * ‖@inner ℂ _ _ (e 1) x‖ ^ 2 := by
    intro x
    rw [rayleigh_hermitian_spectral hQ x, Fin.sum_univ_two]
  have hnorm_coords : ∀ x : EuclideanSpace ℂ (Fin 2),
      ‖@inner ℂ _ _ (e 0) x‖ ^ 2 + ‖@inner ℂ _ _ (e 1) x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    simpa [Fin.sum_univ_two] using sum_sq_norm_inner_eigenvectorBasis hQ x
  by_cases hμ : μ0 = μ1
  · -- Case A: `μ0 = μ1`; since `Qa = 0` and `‖a‖ = 1`, `μ0 = μ1 = 0`, so `Q` vanishes identically
    have hμ0 : μ0 = 0 := by
      have ha1 := hQ_coords a
      have ha2 := hnorm_coords a
      rw [hQa, ← hμ] at ha1
      rw [ha] at ha2
      nlinarith
    have hQ_zero : ∀ x : EuclideanSpace ℂ (Fin 2), (rayleigh Q x).re = 0 := by
      intro x; rw [hQ_coords x, ← hμ, hμ0]; ring
    -- Rotate `b` by a unit phase `ω` so that `Re ⟪a, ω • b⟫ ≥ 0`, keeping `‖(1-s)a + s(ωb)‖ > 0`
    let z : ℂ := @inner ℂ _ _ a b
    let ω : ℂ := if hz : z = 0 then 1 else star z / (‖z‖ : ℂ)
    have hω_norm : ‖ω‖ = 1 := by
      dsimp only [ω]
      split_ifs with hz
      · simp
      · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz)]
    let b' : EuclideanSpace ℂ (Fin 2) := ω • b
    have hb'_norm : ‖b'‖ = 1 := by rw [norm_smul, hω_norm, hb, one_mul]
    have hre_inner : 0 ≤ (@inner ℂ _ _ a b').re := by
      dsimp only [b', ω]
      rw [inner_smul_right]
      split_ifs with hz
      · change 0 ≤ (1 * z).re; rw [hz]; simp
      · have hmul : (star z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ) := by
          have hz_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
          rw [div_mul_eq_mul_div, mul_comm (star z), Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          push_cast
          field_simp [hz_ne]
        change 0 ≤ ((star z / (‖z‖ : ℂ)) * z).re
        rw [hmul, Complex.ofReal_re]
        exact norm_nonneg z
    let raw : ℝ → EuclideanSpace ℂ (Fin 2) := fun s ↦ ((1 - s : ℝ) : ℂ) • a + (s : ℂ) • b'
    have hraw_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, raw s ≠ 0 := by
      intro s hs h0
      have hsq : ‖raw s‖ ^ 2 = (1 - s) ^ 2 + s ^ 2 + 2 * (1 - s) * s * (@inner ℂ _ _ a b').re := by
        rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          ha, hb'_norm, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        have hre : (((1 - s : ℝ) : ℂ) * ((s : ℂ) * @inner ℂ _ _ a b')).re =
            (1 - s) * s * (@inner ℂ _ _ a b').re := by
          rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        change (1 - s) ^ 2 + 2 * (((1 - s : ℝ) : ℂ) * ((s : ℂ) * @inner ℂ _ _ a b')).re + s ^ 2 = _
        rw [hre]; ring
      have hpos : 0 < ‖raw s‖ ^ 2 := by
        have hs0 : 0 ≤ s := hs.1
        have hs1 : s ≤ 1 := hs.2
        have hterm : 0 ≤ 2 * (1 - s) * s * (@inner ℂ _ _ a b').re := by
          have h1 : 0 ≤ 2 * (1 - s) * s := by nlinarith
          exact mul_nonneg h1 hre_inner
        have hquad : 0 < (1 - s) ^ 2 + s ^ 2 := by nlinarith [sq_nonneg (2 * s - 1)]
        linarith
      rw [h0, norm_zero] at hpos
      norm_num at hpos
    let u : ℝ → EuclideanSpace ℂ (Fin 2) := fun s ↦ ((‖raw s‖⁻¹ : ℝ) : ℂ) • raw s
    have hu_cont : ContinuousOn u (Set.Icc 0 1) := by
      have hraw_cont : Continuous raw := by
        dsimp only [raw]
        exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
          continuous_const).add ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
      refine ContinuousOn.smul (f := fun s ↦ ((‖raw s‖⁻¹ : ℝ) : ℂ)) (g := raw) ?_ hraw_cont.continuousOn
      exact Complex.continuous_ofReal.comp_continuousOn
        (hraw_cont.norm.continuousOn.inv₀ fun s hs ↦ norm_ne_zero_iff.mpr (hraw_ne s hs))
    let φ : ℝ → ℝ := fun s ↦ (rayleigh P (u s)).re
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      (Complex.continuous_re.comp (continuous_rayleigh P)).comp_continuousOn hu_cont
    have hu0 : u 0 = a := by
      simp [u, raw, ha]
    have hu1 : u 1 = b' := by
      simp [u, raw, hb'_norm]
    have hφ0 : φ 0 = 0 := by dsimp only [φ]; rw [hu0, hPa]
    have hφ1 : φ 1 = 1 := by
      dsimp only [φ]
      rw [hu1]
      dsimp only [b']
      rw [rayleigh_norm_one_mul_phase P ω hω_norm b, hPb]
    have ht_mem : t ∈ Set.Icc (φ 0) (φ 1) := by rw [hφ0, hφ1]; exact ⟨ht0, ht1⟩
    obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc zero_le_one hφ_cont ht_mem
    refine ⟨u s, ?_, ?_⟩
    · dsimp only [u]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hraw_ne s hs))]
    · dsimp only [φ] at hφs
      rw [hray_decomp (u s), hQ_zero (u s), hφs]
      simp
  · -- Case B: `μ0 ≠ μ1`; moduli `r0, r1` are uniquely fixed by `Qa = Qb = 0`, vary relative phase!
    have ha_sq0 : ‖@inner ℂ _ _ (e 0) a‖ ^ 2 = μ1 / (μ1 - μ0) := by
      have h1 := hQ_coords a; rw [hQa] at h1
      have h2 := hnorm_coords a; rw [ha] at h2
      have hsub : μ1 - μ0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
      rw [eq_div_iff hsub]
      linear_combination μ1 * h2 + h1
    have hb_sq0 : ‖@inner ℂ _ _ (e 0) b‖ ^ 2 = μ1 / (μ1 - μ0) := by
      have h1 := hQ_coords b; rw [hQb] at h1
      have h2 := hnorm_coords b; rw [hb] at h2
      have hsub : μ1 - μ0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
      rw [eq_div_iff hsub]
      linear_combination μ1 * h2 + h1
    have ha_sq1 : ‖@inner ℂ _ _ (e 1) a‖ ^ 2 = -μ0 / (μ1 - μ0) := by
      have h2 := hnorm_coords a; rw [ha, ha_sq0] at h2
      have hsub : μ1 - μ0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
      field_simp [hsub] at h2 ⊢; linarith
    have hb_sq1 : ‖@inner ℂ _ _ (e 1) b‖ ^ 2 = -μ0 / (μ1 - μ0) := by
      have h2 := hnorm_coords b; rw [hb, hb_sq0] at h2
      have hsub : μ1 - μ0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
      field_simp [hsub] at h2 ⊢; linarith
    let r0 : ℝ := ‖@inner ℂ _ _ (e 0) a‖
    let r1 : ℝ := ‖@inner ℂ _ _ (e 1) a‖
    have hr0_eq : ‖@inner ℂ _ _ (e 0) b‖ = r0 := by
      have hsq : ‖@inner ℂ _ _ (e 0) b‖ ^ 2 = r0 ^ 2 := hb_sq0.trans ha_sq0.symm
      nlinarith [norm_nonneg (@inner ℂ _ _ (e 0) b), norm_nonneg (@inner ℂ _ _ (e 0) a)]
    have hr1_eq : ‖@inner ℂ _ _ (e 1) b‖ = r1 := by
      have hsq : ‖@inner ℂ _ _ (e 1) b‖ ^ 2 = r1 ^ 2 := hb_sq1.trans ha_sq1.symm
      nlinarith [norm_nonneg (@inner ℂ _ _ (e 1) b), norm_nonneg (@inner ℂ _ _ (e 1) a)]
    have hr_sum : r0 ^ 2 + r1 ^ 2 = 1 := by
      simpa [r0, r1, ha] using hnorm_coords a
    have hr_Q : μ0 * r0 ^ 2 + μ1 * r1 ^ 2 = 0 := by
      simpa [r0, r1, hQa] using (hQ_coords a).symm
    -- Phase curve `c(θ) = r0 • e 0 + (r1 * exp(i θ)) • e 1`
    let c : ℝ → EuclideanSpace ℂ (Fin 2) := fun θ ↦
      (r0 : ℂ) • e 0 + ((r1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • e 1
    have hc_inner0 : ∀ θ : ℝ, @inner ℂ _ _ (e 0) (c θ) = (r0 : ℂ) := fun θ ↦ by
      dsimp only [c]
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal 0 0, orthonormal_iff_ite.mp e.orthonormal 0 1]
      simp
    have hc_inner1 : ∀ θ : ℝ,
        @inner ℂ _ _ (e 1) (c θ) = (r1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := fun θ ↦ by
      dsimp only [c]
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal 1 0, orthonormal_iff_ite.mp e.orthonormal 1 1]
      simp
    have hc_norm : ∀ θ : ℝ, ‖c θ‖ = 1 := fun θ ↦ by
      have hsq := hnorm_coords (c θ)
      rw [hc_inner0 θ, hc_inner1 θ, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (norm_nonneg _), hr_sum] at hsq
      nlinarith [norm_nonneg (c θ)]
    have hc_Q : ∀ θ : ℝ, (rayleigh Q (c θ)).re = 0 := fun θ ↦ by
      rw [hQ_coords (c θ), hc_inner0 θ, hc_inner1 θ, norm_mul, Complex.norm_real,
        Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _), hr_Q]
    -- Match `a` and `b` up to global unit phases at angles `θa` and `θb`
    let α0 := (@inner ℂ _ _ (e 0) a).arg
    let α1 := (@inner ℂ _ _ (e 1) a).arg
    let β0 := (@inner ℂ _ _ (e 0) b).arg
    let β1 := (@inner ℂ _ _ (e 1) b).arg
    let θa : ℝ := α1 - α0
    let θb : ℝ := β1 - β0
    have ha_match : Complex.exp ((α0 : ℂ) * Complex.I) • c θa = a := by
      apply e.repr.injective
      ext i
      simp only [OrthonormalBasis.repr_apply_apply]
      fin_cases i
      · change @inner ℂ _ _ (e 0) (Complex.exp ((α0 : ℂ) * Complex.I) • c θa) = @inner ℂ _ _ (e 0) a
        rw [inner_smul_right, hc_inner0]
        change Complex.exp ((α0 : ℂ) * Complex.I) * (r0 : ℂ) = @inner ℂ _ _ (e 0) a
        rw [mul_comm]
        exact Complex.norm_mul_exp_arg_mul_I (@inner ℂ _ _ (e 0) a)
      · change @inner ℂ _ _ (e 1) (Complex.exp ((α0 : ℂ) * Complex.I) • c θa) = @inner ℂ _ _ (e 1) a
        rw [inner_smul_right, hc_inner1]
        change Complex.exp ((α0 : ℂ) * Complex.I) *
            ((r1 : ℂ) * Complex.exp (((α1 - α0 : ℝ) : ℂ) * Complex.I)) = @inner ℂ _ _ (e 1) a
        have hexp : Complex.exp ((α0 : ℂ) * Complex.I) *
            Complex.exp (((α1 - α0 : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((α1 : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← mul_assoc, mul_comm (Complex.exp _) (r1 : ℂ), mul_assoc, hexp]
        exact Complex.norm_mul_exp_arg_mul_I (@inner ℂ _ _ (e 1) a)
    have hb_match : Complex.exp ((β0 : ℂ) * Complex.I) • c θb = b := by
      apply e.repr.injective
      ext i
      simp only [OrthonormalBasis.repr_apply_apply]
      fin_cases i
      · change @inner ℂ _ _ (e 0) (Complex.exp ((β0 : ℂ) * Complex.I) • c θb) = @inner ℂ _ _ (e 0) b
        rw [inner_smul_right, hc_inner0]
        change Complex.exp ((β0 : ℂ) * Complex.I) * (r0 : ℂ) = @inner ℂ _ _ (e 0) b
        rw [mul_comm, ← hr0_eq]
        exact Complex.norm_mul_exp_arg_mul_I (@inner ℂ _ _ (e 0) b)
      · change @inner ℂ _ _ (e 1) (Complex.exp ((β0 : ℂ) * Complex.I) • c θb) = @inner ℂ _ _ (e 1) b
        rw [inner_smul_right, hc_inner1]
        change Complex.exp ((β0 : ℂ) * Complex.I) *
            ((r1 : ℂ) * Complex.exp (((β1 - β0 : ℝ) : ℂ) * Complex.I)) = @inner ℂ _ _ (e 1) b
        have hexp : Complex.exp ((β0 : ℂ) * Complex.I) *
            Complex.exp (((β1 - β0 : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((β1 : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← mul_assoc, mul_comm (Complex.exp _) (r1 : ℂ), mul_assoc, hexp, ← hr1_eq]
        exact Complex.norm_mul_exp_arg_mul_I (@inner ℂ _ _ (e 1) b)
    let ψ : ℝ → ℝ := fun θ ↦ (rayleigh P (c θ)).re
    have hc_cont : Continuous c := by
      dsimp only [c]
      exact continuous_const.add
        ((continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).smul continuous_const)
    have hψ_cont : Continuous ψ :=
      (Complex.continuous_re.comp (continuous_rayleigh P)).comp hc_cont
    have hψa : ψ θa = 0 := by
      dsimp only [ψ]
      rw [← rayleigh_norm_one_mul_phase P (Complex.exp ((α0 : ℂ) * Complex.I))
        (Complex.norm_exp_ofReal_mul_I α0) (c θa), ha_match, hPa]
    have hψb : ψ θb = 1 := by
      dsimp only [ψ]
      rw [← rayleigh_norm_one_mul_phase P (Complex.exp ((β0 : ℂ) * Complex.I))
        (Complex.norm_exp_ofReal_mul_I β0) (c θb), hb_match, hPb]
    have hex_θ : ∃ θ : ℝ, ψ θ = t := by
      rcases le_total θa θb with hab | hba
      · have ht_mem : t ∈ Set.Icc (ψ θa) (ψ θb) := by rw [hψa, hψb]; exact ⟨ht0, ht1⟩
        obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hab hψ_cont.continuousOn ht_mem
        exact ⟨θ, hθ⟩
      · have ht_mem : t ∈ Set.Icc (ψ θa) (ψ θb) := by rw [hψa, hψb]; exact ⟨ht0, ht1⟩
        obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' hba hψ_cont.continuousOn ht_mem
        exact ⟨θ, hθ⟩
    obtain ⟨θ, hθ⟩ := hex_θ
    refine ⟨c θ, hc_norm θ, ?_⟩
    dsimp only [ψ] at hθ
    rw [hray_decomp (c θ), hc_Q θ, hθ]
    simp

/-- **Toeplitz–Hausdorff Theorem**: for every `n : ℕ` and every complex `n × n` matrix `A`,
the true numerical range `numericalRange A` is convex in `ℂ`. -/
theorem convex_numericalRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Convex ℝ (numericalRange A) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  obtain ⟨u, hu, rfl⟩ := hz₁
  obtain ⟨v, hv, rfl⟩ := hz₂
  by_cases hzeq : rayleigh A u = rayleigh A v
  · refine ⟨u, hu, ?_⟩
    rw [← hzeq, ← add_smul, hab, one_smul]
  -- Gram–Schmidt orthonormal pair `(e0, e1)` spanning `u, v`
  let α : ℂ := @inner ℂ _ _ u v
  let w : EuclideanSpace ℂ (Fin n) := v - α • u
  have hw_ortho : @inner ℂ _ _ u w = 0 := by
    dsimp only [w, α]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv_eq : v = α • u := sub_eq_zero.mp hw0
    have hα_norm : ‖α‖ = 1 := by
      have h1 : ‖v‖ = ‖α‖ * ‖u‖ := by rw [hv_eq, norm_smul]
      rw [hv, hu, mul_one] at h1
      exact h1.symm
    have hsame : rayleigh A v = rayleigh A u := by
      rw [hv_eq, rayleigh_norm_one_mul_phase A α hα_norm u]
    exact hzeq hsame.symm
  let e0 : EuclideanSpace ℂ (Fin n) := u
  let e1 : EuclideanSpace ℂ (Fin n) := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have he0_norm : ‖e0‖ = 1 := hu
  have he1_norm : ‖e1‖ = 1 := by
    dsimp only [e1]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have he01_ortho : @inner ℂ _ _ e0 e1 = 0 := by
    dsimp only [e0, e1]
    rw [inner_smul_right, hw_ortho, mul_zero]
  have he10_ortho : @inner ℂ _ _ e1 e0 = 0 := by
    rw [← inner_conj_symm, he01_ortho, map_zero]
  -- Embed `ℂ²` isometrically into `span {e0, e1}`
  let ι : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin n) := fun c ↦
    c.ofLp 0 • e0 + c.ofLp 1 • e1
  have hι_norm : ∀ c : EuclideanSpace ℂ (Fin 2), ‖ι c‖ = ‖c‖ := fun c ↦ by
    have hsq : ‖ι c‖ ^ 2 = ‖c‖ ^ 2 := by
      dsimp only [ι]
      rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, he0_norm, he1_norm, mul_one, mul_one,
        inner_smul_left, inner_smul_right, he01_ortho, mul_zero, mul_zero, map_zero,
        mul_zero, add_zero, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
    nlinarith [norm_nonneg (ι c), norm_nonneg c]
  -- `2 × 2` compression `B_{pq} = ⟪e_p, A e_q⟫`
  let basis2 : Fin 2 → EuclideanSpace ℂ (Fin n) := ![e0, e1]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun p q ↦ @inner ℂ _ _ (basis2 p) (matApply A (basis2 q))
  have hray_B : ∀ c : EuclideanSpace ℂ (Fin 2), rayleigh B c = rayleigh A (ι c) := fun c ↦ by
    rw [rayleigh_eq_sum]
    have hAι : matApply A (ι c) = c.ofLp 0 • matApply A e0 + c.ofLp 1 • matApply A e1 := by
      apply WithLp.ofLp_injective 2
      change A.mulVec (c.ofLp 0 • e0 + c.ofLp 1 • e1).ofLp =
        (c.ofLp 0 • matApply A e0 + c.ofLp 1 • matApply A e1).ofLp
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, matApply]
    unfold rayleigh
    rw [hAι]
    dsimp only [ι]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_smul_left e0, inner_smul_left e0,
      inner_smul_left e1, inner_smul_left e1]
    simp only [Fin.sum_univ_two, B, basis2, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def]
    ring
  -- Normalize `B` to `M = (z₂ - z₁)⁻¹ • (B - z₁ • 1)`
  let z1 : ℂ := rayleigh A u
  let z2 : ℂ := rayleigh A v
  have hdz : z2 - z1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hzeq)
  let M : Matrix (Fin 2) (Fin 2) ℂ := (z2 - z1)⁻¹ • (B - z1 • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hray_M : ∀ c : EuclideanSpace ℂ (Fin 2), ‖c‖ = 1 →
      rayleigh M c = (z2 - z1)⁻¹ * (rayleigh A (ι c) - z1) := by
    intro c hc
    dsimp only [M]
    rw [rayleigh_smul, rayleigh_sub, rayleigh_smul, hray_B c]
    have hone : rayleigh (1 : Matrix (Fin 2) (Fin 2) ℂ) c = 1 := by
      have h1 : matApply (1 : Matrix (Fin 2) (Fin 2) ℂ) c = c := by
        apply WithLp.ofLp_injective 2; simp [matApply]
      unfold rayleigh
      rw [h1, inner_self_eq_norm_sq_to_K, hc]; norm_num
    rw [hone, mul_one]
  let c0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![α, (‖w‖ : ℂ)]
  have hι0 : ι c0 = u := by simp [ι, c0, e0]
  have hι1 : ι c1 = v := by
    dsimp only [ι, c1, e0, e1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne),
      Complex.ofReal_one, one_smul]
    dsimp only [w]
    abel
  have hc0_norm : ‖c0‖ = 1 := by rw [← hι_norm c0, hι0, hu]
  have hc1_norm : ‖c1‖ = 1 := by rw [← hι_norm c1, hι1, hv]
  have hMc0 : rayleigh M c0 = 0 := by rw [hray_M c0 hc0_norm, hι0]; simp [z1]
  have hMc1 : rayleigh M c1 = 1 := by
    rw [hray_M c1 hc1_norm, hι1]; exact inv_mul_cancel₀ hdz
  have hb_le1 : b ≤ 1 := by linarith
  obtain ⟨c, hc_norm, hMc⟩ := numericalRange_two_contains_unit_interval M hc0_norm hc1_norm
    hMc0 hMc1 hb hb_le1
  refine ⟨ι c, by rw [hι_norm c, hc_norm], ?_⟩
  rw [hray_M c hc_norm] at hMc
  have hEq : rayleigh A (ι c) - z1 = (b : ℂ) * (z2 - z1) := by
    have hmul := congrArg (fun x : ℂ ↦ (z2 - z1) * x) hMc
    rw [← mul_assoc, mul_inv_cancel₀ hdz, one_mul] at hmul
    rw [hmul, mul_comm]
  have ha_eq : a = 1 - b := by linarith
  change rayleigh A (ι c) = a • z1 + b • z2
  rw [Complex.real_smul, Complex.real_smul, ha_eq]
  push_cast
  linear_combination hEq

/-! ### Compactness and Hahn–Banach Support Equivalence -/

theorem isCompact_numericalRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsCompact (numericalRange A) := by
  have heq : numericalRange A = rayleigh A '' Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    ext z
    simp [numericalRange]
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).image (continuous_rayleigh A)

/-- Support-function characterization of numerical range inclusion: for `n > 0`,
`W(A) ⊆ W(B) ↔ ∀ θ : ℝ, supportMax θ A ≤ supportMax θ B`. -/
theorem numericalRange_subset_iff_supportMax_le {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    numericalRange A ⊆ numericalRange B ↔ ∀ θ : ℝ, supportMax θ A ≤ supportMax θ B := by
  constructor
  · intro hsub θ
    rw [supportMax_le_iff hn θ A]
    intro x hx
    have hmem : rayleigh A x ∈ numericalRange B := hsub ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hy_eq⟩ := hmem
    rw [rayleigh_hermitianPart_re, ← hy_eq, ← rayleigh_hermitianPart_re]
    exact rayleigh_hermitianPart_le_supportMax hn θ B hy
  · intro hsup z hz
    by_contra hnot
    have hconv : Convex ℝ (numericalRange B) := convex_numericalRange B
    have hclosed : IsClosed (numericalRange B) := (isCompact_numericalRange B).isClosed
    obtain ⟨f, u, hfz, hfB⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
    -- Represent `-f : ℂ →L[ℝ] ℝ` as `w ↦ (c * w).re` for `c = (-f 1) - (-f I) * I`
    let c : ℂ := ⟨-f 1, f Complex.I⟩
    have hf_repr : ∀ w : ℂ, -f w = (c * w).re := by
      intro w
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp [c, Complex.mul_re]
      ring
    have hc_ne : c ≠ 0 := by
      intro hc0
      obtain ⟨x0, hx0, _⟩ := exists_unit_rayleigh_eq_supportMax hn 0 B
      have hwB : rayleigh B x0 ∈ numericalRange B := ⟨x0, hx0, rfl⟩
      have hlt : f z < f (rayleigh B x0) := hfz.trans (hfB _ hwB)
      have h1 : -f z = 0 := by rw [hf_repr, hc0, zero_mul, Complex.zero_re]
      have h2 : -f (rayleigh B x0) = 0 := by rw [hf_repr, hc0, zero_mul, Complex.zero_re]
      linarith
    let θ : ℝ := c.arg
    have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    have hcexp : ∀ w : ℂ, (c * w).re = ‖c‖ * (Complex.exp ((θ : ℂ) * Complex.I) * w).re := fun w ↦ by
      have hmul : c * w = (‖c‖ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * w) := by
        rw [← mul_assoc, Complex.norm_mul_exp_arg_mul_I c]
      rw [hmul, Complex.re_ofReal_mul]
    obtain ⟨xB, hxB, hsupB⟩ := exists_unit_rayleigh_eq_supportMax hn θ B
    have hB_mem : rayleigh B xB ∈ numericalRange B := ⟨xB, hxB, rfl⟩
    have hlt_f : -f (rayleigh B xB) < -f z := by
      have h1 := hfB _ hB_mem
      linarith
    rw [hf_repr, hf_repr, hcexp, hcexp] at hlt_f
    have hlt_re : (Complex.exp ((θ : ℂ) * Complex.I) * rayleigh B xB).re <
        (Complex.exp ((θ : ℂ) * Complex.I) * z).re :=
      lt_of_mul_lt_mul_left hlt_f hcnorm.le
    obtain ⟨xA, hxA, rfl⟩ := hz
    have hsupA_ge : 2 * (Complex.exp ((θ : ℂ) * Complex.I) * rayleigh A xA).re ≤ supportMax θ A := by
      rw [← rayleigh_hermitianPart_re]
      exact rayleigh_hermitianPart_le_supportMax hn θ A hxA
    have hsupB_eq : supportMax θ B = 2 * (Complex.exp ((θ : ℂ) * Complex.I) * rayleigh B xB).re := by
      rw [← hsupB, rayleigh_hermitianPart_re]
    linarith [hsup θ]

/-! ### Dihedral `D_n` Invariance of `W(S(w))` and `λ_θ(w)` -/

theorem numericalRange_dihedral {n : ℕ} (w : Fin n → ℝ) {P : Equiv.Perm (Fin n)}
    (hP : IsDihedralPerm P) :
    numericalRange (weightedCyclicShift (w ∘ P)) = numericalRange (weightedCyclicShift w) := by
  by_cases hn0 : n = 0
  · subst hn0; ext z; simp [numericalRange, Subsingleton.elim _ (0 : EuclideanSpace ℂ (Fin 0))]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  -- Prove inclusion `W(S(w ∘ Q)) ⊆ W(S(w))` for every dihedral `Q`, then apply to `P` and `P⁻¹`.
  have hsub_gen : ∀ (v : Fin n → ℝ) (Q : Equiv.Perm (Fin n)), IsDihedralPerm Q →
      numericalRange (weightedCyclicShift (v ∘ Q)) ⊆ numericalRange (weightedCyclicShift v) := by
    intro v Q hQ z hz
    obtain ⟨x, hx, rfl⟩ := hz
    rcases hQ with ⟨s, hshift | hrev⟩
    · -- Cyclic shift `Q i = (i + s) % n`
      let y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun k ↦ x.ofLp (Q⁻¹ k))
      have hy_norm : ‖y‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ k : Fin n, ‖y.ofLp k‖ ^ 2 = ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 :=
          Equiv.sum_comp Q⁻¹ (fun i : Fin n ↦ ‖x.ofLp i‖ ^ 2)
        rw [hsum, ← EuclideanSpace.norm_eq, hx]
      refine ⟨y, hy_norm, ?_⟩
      rw [rayleigh_weightedCyclicShift hn, rayleigh_weightedCyclicShift hn]
      rw [← Equiv.sum_comp Q]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hQinv : Q⁻¹ (Q i) = i := Equiv.symm_apply_apply Q i
      have hsucc : Q⁻¹ ⟨((Q i).val + 1) % n, Nat.mod_lt _ hn⟩ =
          ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
        apply Q.injective
        change Q (Q.symm _) = _
        rw [Equiv.apply_symm_apply]
        ext
        rw [hshift ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩, hshift i]
        dsimp only
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; omega
      simp only [y, hQinv, hsucc, Function.comp_apply]
    · -- Reversal `Q i = (s + (n - 1 - i)) % n`: conjugate and reindex!
      let nextP : Equiv.Perm (Fin n) :=
        { toFun := fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
          invFun := fun i ↦ ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ hn⟩
          left_inv := fun i ↦ by
            ext; dsimp only
            rw [Nat.mod_add_mod]
            calc (i.val + 1 + (n - 1)) % n = (i.val + n) % n := by congr 1; omega
              _ = i.val % n := Nat.add_mod_right _ _
              _ = i.val := Nat.mod_eq_of_lt i.isLt
          right_inv := fun i ↦ by
            ext; dsimp only
            rw [Nat.mod_add_mod]
            calc (i.val + (n - 1) + 1) % n = (i.val + n) % n := by congr 1; omega
              _ = i.val % n := Nat.add_mod_right _ _
              _ = i.val := Nat.mod_eq_of_lt i.isLt }
      let ψ : Equiv.Perm (Fin n) := Q⁻¹.trans nextP
      let y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun k ↦ star (x.ofLp (ψ k)))
      have hy_norm : ‖y‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ k : Fin n, ‖y.ofLp k‖ ^ 2 = ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 := by
          simp only [y, norm_star]
          exact Equiv.sum_comp ψ (fun i : Fin n ↦ ‖x.ofLp i‖ ^ 2)
        rw [hsum, ← EuclideanSpace.norm_eq, hx]
      refine ⟨y, hy_norm, ?_⟩
      rw [rayleigh_weightedCyclicShift hn, rayleigh_weightedCyclicShift hn]
      rw [← Equiv.sum_comp Q]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hψ1 : ψ (Q i) = ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
        change nextP (Q.symm (Q i)) = _
        rw [Equiv.symm_apply_apply]
        rfl
      have hψ2 : ψ ⟨((Q i).val + 1) % n, Nat.mod_lt _ hn⟩ = i := by
        change nextP (Q.symm ⟨((Q i).val + 1) % n, Nat.mod_lt _ hn⟩) = i
        apply nextP.symm.injective
        rw [Equiv.symm_apply_apply]
        apply Q.injective
        rw [Equiv.apply_symm_apply]
        ext
        rw [hrev (nextP.symm i), hrev i]
        change ((s + (n - 1 - i.val)) % n + 1) % n =
          (s + (n - 1 - (i.val + (n - 1)) % n)) % n
        by_cases hi0 : i.val = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          rw [Nat.mod_add_mod]
          calc (s + (n - 1 - 0) + 1) % n = (s + n) % n := by congr 1; omega
            _ = s % n := Nat.add_mod_right _ _
            _ = (s + (n - 1 - (n - 1))) % n := by congr 1; omega
        · have himod : (i.val + (n - 1)) % n = i.val - 1 := by
            calc (i.val + (n - 1)) % n = ((i.val - 1) + n) % n := by congr 1; omega
              _ = (i.val - 1) % n := Nat.add_mod_right _ _
              _ = i.val - 1 := Nat.mod_eq_of_lt (by omega)
          rw [himod, Nat.mod_add_mod]
          congr 1; omega
      simp only [y, hψ1, hψ2, star_star, Function.comp_apply]
      ring
  apply Set.Subset.antisymm
  · exact hsub_gen w P hP
  · have h := hsub_gen (w ∘ P) P⁻¹ (isDihedralPerm_inv hP)
    have hcomp : (w ∘ P) ∘ (P⁻¹ : Equiv.Perm (Fin n)) = w := by
      ext i; exact congrArg w (Equiv.apply_symm_apply P i)
    rwa [hcomp] at h

theorem shiftSupport_dihedral {n : ℕ} (hn : 0 < n) (θ : ℝ) (w : Fin n → ℝ)
    {P : Equiv.Perm (Fin n)} (hP : IsDihedralPerm P) :
    shiftSupport θ (w ∘ P) = shiftSupport θ w := by
  have heq := numericalRange_dihedral w hP
  have h1 := (numericalRange_subset_iff_supportMax_le hn _ _).mp heq.subset θ
  have h2 := (numericalRange_subset_iff_supportMax_le hn _ _).mp heq.symm.subset θ
  exact le_antisymm h1 h2

/-! ### Uniform Lipschitz Bound `|λ_θ(w) - λ_θ(v)| ≤ 2 ‖w - v‖_∞` -/

lemma abs_rayleigh_shiftHermitian_le {n : ℕ} (hn : 0 < n) (θ : ℝ) (u : Fin n → ℝ)
    (M : ℝ) (hM : ∀ i : Fin n, |u i| ≤ M) {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
    |(rayleigh (shiftHermitian θ u) x).re| ≤ 2 * M := by
  rw [rayleigh_hermitianPart_re, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hre : |(Complex.exp ((θ : ℂ) * Complex.I) * rayleigh (weightedCyclicShift u) x).re| ≤
      ‖rayleigh (weightedCyclicShift u) x‖ := by
    calc |(Complex.exp ((θ : ℂ) * Complex.I) * rayleigh (weightedCyclicShift u) x).re|
        ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * rayleigh (weightedCyclicShift u) x‖ :=
          Complex.abs_re_le_norm _
      _ = ‖rayleigh (weightedCyclicShift u) x‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hMnn : 0 ≤ M := (abs_nonneg (u ⟨0, hn⟩)).trans (hM ⟨0, hn⟩)
  have hshift : ‖rayleigh (weightedCyclicShift u) x‖ ≤ M := by
    rw [rayleigh_weightedCyclicShift hn]
    calc ‖∑ i : Fin n, star (x.ofLp i) * (u i : ℂ) * x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩‖
        ≤ ∑ i : Fin n, ‖star (x.ofLp i) * (u i : ℂ) * x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin n, |u i| * (‖x.ofLp i‖ * ‖x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩‖) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]; ring
      _ ≤ ∑ i : Fin n, M * ((‖x.ofLp i‖ ^ 2 + ‖x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩‖ ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have ham : ‖x.ofLp i‖ * ‖x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩‖ ≤
              (‖x.ofLp i‖ ^ 2 + ‖x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖x.ofLp i‖ - ‖x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩‖)]
          calc |u i| * (‖x.ofLp i‖ * ‖x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩‖)
              ≤ M * (‖x.ofLp i‖ * ‖x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩‖) :=
                mul_le_mul_of_nonneg_right (hM i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ ≤ M * ((‖x.ofLp i‖ ^ 2 + ‖x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩‖ ^ 2) / 2) :=
                mul_le_mul_of_nonneg_left ham hMnn
      _ = M * ((∑ i : Fin n, ‖x.ofLp i‖ ^ 2 +
            ∑ i : Fin n, ‖x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩‖ ^ 2) / 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      _ = M * ((‖x‖ ^ 2 + ‖x‖ ^ 2) / 2) := by
          have hrot : ∑ i : Fin n, ‖x.ofLp ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩‖ ^ 2 =
              ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 := by
            let nextP : Equiv.Perm (Fin n) :=
              { toFun := fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
                invFun := fun i ↦ ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ hn⟩
                left_inv := fun i ↦ by
                  ext; dsimp only; rw [Nat.mod_add_mod]
                  calc (i.val + 1 + (n - 1)) % n = (i.val + n) % n := by congr 1; omega
                    _ = i.val % n := Nat.add_mod_right _ _
                    _ = i.val := Nat.mod_eq_of_lt i.isLt
                right_inv := fun i ↦ by
                  ext; dsimp only; rw [Nat.mod_add_mod]
                  calc (i.val + (n - 1) + 1) % n = (i.val + n) % n := by congr 1; omega
                    _ = i.val % n := Nat.add_mod_right _ _
                    _ = i.val := Nat.mod_eq_of_lt i.isLt }
            exact Equiv.sum_comp nextP (fun i : Fin n ↦ ‖x.ofLp i‖ ^ 2)
          have hnorm_sq : ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          rw [hrot, hnorm_sq]
      _ = M := by rw [hx]; ring
  linarith

theorem abs_shiftSupport_sub_le {n : ℕ} (hn : 0 < n) (θ : ℝ) (w v : Fin n → ℝ)
    (M : ℝ) (hM : ∀ i : Fin n, |w i - v i| ≤ M) :
    |shiftSupport θ w - shiftSupport θ v| ≤ 2 * M := by
  have hone : ∀ (a b : Fin n → ℝ), (∀ i : Fin n, |a i - b i| ≤ M) →
      shiftSupport θ a ≤ shiftSupport θ b + 2 * M := by
    intro a b hab
    rw [shiftSupport, supportMax_le_iff hn]
    intro x hx
    have hsplit : shiftHermitian θ a = shiftHermitian θ b + shiftHermitian θ (a - b) := by
      unfold shiftHermitian
      rw [← hermitianPart_add, ← weightedCyclicShift_add, add_sub_cancel]
    have hre : (rayleigh (shiftHermitian θ a) x).re =
        (rayleigh (shiftHermitian θ b) x).re + (rayleigh (shiftHermitian θ (a - b)) x).re := by
      rw [hsplit, rayleigh_add, Complex.add_re]
    rw [hre]
    have h1 := rayleigh_hermitianPart_le_supportMax hn θ (weightedCyclicShift b) hx
    have h2 := (abs_le.mp (abs_rayleigh_shiftHermitian_le hn θ (a - b) M hab hx)).2
    linarith
  have h1 := hone w v hM
  have h2 := hone v w (fun i ↦ by rw [abs_sub_comm]; exact hM i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TruthMines.Results.CyclicShiftRearrangement
