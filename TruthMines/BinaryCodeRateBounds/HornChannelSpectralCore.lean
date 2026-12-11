import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Order.Compact
import TruthMines.BinaryCodeRateBounds.ClassicalQuantumPrettyGoodBarriers

/-!
# Spectral Entropy Core, Weierstrass Continuity, and Klein–Bogoliubov Bounds for Real Horn Channels

Finite-dimensional real symmetric / orthogonal (`O(r + 1)`) matrix-analytic foundation for the real
subfamily of Gay, Jeronimo, and Liu's infinite Horn–channel hierarchy (`arXiv:2608.20287`,
Section 8 after Eq. (103) and Section 9).
-/

set_option autoImplicit false

namespace TruthMines.BinaryCodeRateBounds

open scoped BigOperators Matrix Polynomial ComplexOrder
open Set Unitary

/-! ## Orthogonal eigenvector helper and unnormalized matrix von Neumann entropy -/

theorem isHermitian_spectral_orth {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {M : Matrix Idx Idx ℝ} (hM : M.IsHermitian) :
    let U : Matrix Idx Idx ℝ := (hM.eigenvectorUnitary : Matrix Idx Idx ℝ)
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
  dsimp
  set U : Matrix Idx Idx ℝ := (hM.eigenvectorUnitary : Matrix Idx Idx ℝ)
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    rw [← hstar]
    exact Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    have hs := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, hstar] using hs
  exact ⟨hUtU, hUUt, hspec⟩

/-- Base-two Shannon entropy summand `-(x ln x) / ln 2` (equals `0` at `x = 0`). -/
noncomputable def shannonTerm (x : ℝ) : ℝ :=
  -(x * Real.log x) / Real.log (2 : ℝ)

theorem shannonTerm_zero : shannonTerm 0 = 0 := by
  simp [shannonTerm]

theorem shannonTerm_one : shannonTerm 1 = 0 := by
  simp [shannonTerm]

theorem continuous_shannonTerm : Continuous shannonTerm :=
  Real.continuous_mul_log.neg.div_const _

theorem shannonTerm_add_complement (p : ℝ) :
    shannonTerm p + shannonTerm (1 - p) = binaryEntropy p := by
  unfold shannonTerm binaryEntropy
  ring

theorem shannonTerm_mul_pos {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    shannonTerm (c * x) = c * shannonTerm x - (x * c * Real.log c) / Real.log (2 : ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [shannonTerm]
  · unfold shannonTerm
    rw [Real.log_mul (ne_of_gt hc) (ne_of_gt hx_pos)]
    ring

/-- Unnormalized von Neumann entropy `S(M) = -tr(M log₂ M)` of a real matrix `M`. -/
noncomputable def vonNeumannEntropy {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (M : Matrix Idx Idx ℝ) : ℝ :=
  if hM : M.IsHermitian then ∑ i : Idx, shannonTerm (hM.eigenvalues i) else 0

theorem vonNeumannEntropy_of_isHermitian {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {M : Matrix Idx Idx ℝ} (hM : M.IsHermitian) :
    vonNeumannEntropy M = ∑ i : Idx, shannonTerm (hM.eigenvalues i) := by
  unfold vonNeumannEntropy
  simp only [hM, ↓reduceDIte]

theorem vonNeumannEntropy_eq_charpoly_roots_sum {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {M : Matrix Idx Idx ℝ} (hM : M.IsHermitian) :
    vonNeumannEntropy M = (M.charpoly.roots.map shannonTerm).sum := by
  rw [vonNeumannEntropy_of_isHermitian hM]
  have hroots : M.charpoly.roots = Multiset.map hM.eigenvalues Finset.univ.val := by
    simpa using hM.roots_charpoly_eq_eigenvalues
  rw [hroots, Multiset.map_map]
  rfl

theorem vonNeumannEntropy_eq_of_charpoly_eq
    {IdxA IdxB : Type} [Fintype IdxA] [DecidableEq IdxA] [Fintype IdxB] [DecidableEq IdxB]
    {MA : Matrix IdxA IdxA ℝ} {MB : Matrix IdxB IdxB ℝ}
    (hMA : MA.IsHermitian) (hMB : MB.IsHermitian) (hchar : MA.charpoly = MB.charpoly) :
    vonNeumannEntropy MA = vonNeumannEntropy MB := by
  rw [vonNeumannEntropy_eq_charpoly_roots_sum hMA, vonNeumannEntropy_eq_charpoly_roots_sum hMB,
    hchar]

theorem vonNeumannEntropy_reindex {IdxA IdxB : Type} [Fintype IdxA] [DecidableEq IdxA]
    [Fintype IdxB] [DecidableEq IdxB] (e : IdxA ≃ IdxB)
    {M : Matrix IdxA IdxA ℝ} (hM : M.IsHermitian) :
    vonNeumannEntropy (Matrix.reindex e e M) = vonNeumannEntropy M := by
  have hMr : (Matrix.reindex e e M).IsHermitian := by
    ext i j
    have hMt : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM
    simpa [Matrix.IsHermitian, Matrix.reindex_apply] using
      congrFun (congrFun hMt (e.symm i)) (e.symm j)
  exact vonNeumannEntropy_eq_of_charpoly_eq hMr hM (Matrix.charpoly_reindex e M)

theorem vonNeumannEntropy_conj_orthogonal {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {M U : Matrix Idx Idx ℝ} (hM : M.IsHermitian) (hU : Uᵀ * U = 1) :
    vonNeumannEntropy (U * M * Uᵀ) = vonNeumannEntropy M := by
  have hUMU : (U * M * Uᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hMt : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM
    simp [Matrix.transpose_mul, hMt, Matrix.mul_assoc]
  have hchar : (U * M * Uᵀ).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  exact vonNeumannEntropy_eq_of_charpoly_eq hUMU hM hchar

theorem isHermitian_diagonal_real {Idx : Type} [DecidableEq Idx] (d : Idx → ℝ) :
    (Matrix.diagonal d).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

theorem vonNeumannEntropy_diagonal {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (d : Idx → ℝ) :
    vonNeumannEntropy (Matrix.diagonal d) = ∑ i : Idx, shannonTerm (d i) := by
  rw [vonNeumannEntropy_eq_charpoly_roots_sum (isHermitian_diagonal_real d),
    Matrix.charpoly_diagonal]
  rw [Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map]
    rfl
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem vonNeumannEntropy_zero (Idx : Type) [Fintype Idx] [DecidableEq Idx] :
    vonNeumannEntropy (0 : Matrix Idx Idx ℝ) = 0 := by
  have hzero : (0 : Matrix Idx Idx ℝ) = Matrix.diagonal (fun _ : Idx => (0 : ℝ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hzero, vonNeumannEntropy_diagonal]
  simp [shannonTerm_zero]

theorem vonNeumannEntropy_fromBlocks_zero
    {IdxA IdxB : Type} [Fintype IdxA] [DecidableEq IdxA] [Fintype IdxB] [DecidableEq IdxB]
    {MA : Matrix IdxA IdxA ℝ} {MB : Matrix IdxB IdxB ℝ}
    (hMA : MA.IsHermitian) (hMB : MB.IsHermitian) :
    vonNeumannEntropy (Matrix.fromBlocks MA 0 0 MB) =
      vonNeumannEntropy MA + vonNeumannEntropy MB := by
  have hBlk : (Matrix.fromBlocks MA 0 0 MB).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose]
    have hAt : MAᵀ = MA := by simpa [Matrix.IsHermitian] using hMA
    have hBt : MBᵀ = MB := by simpa [Matrix.IsHermitian] using hMB
    simp [hAt, hBt]
  rw [vonNeumannEntropy_eq_charpoly_roots_sum hBlk,
    vonNeumannEntropy_eq_charpoly_roots_sum hMA,
    vonNeumannEntropy_eq_charpoly_roots_sum hMB,
    Matrix.charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic MA).ne_zero
      (Matrix.charpoly_monic MB).ne_zero),
    Multiset.map_add, Multiset.sum_add]

theorem vonNeumannEntropy_smul_posSemidef {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {M : Matrix Idx Idx ℝ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 < c) :
    vonNeumannEntropy (c • M) =
      c * vonNeumannEntropy M - (Matrix.trace M * c * Real.log c) / Real.log (2 : ℝ) := by
  obtain ⟨hUtU, _, hspec⟩ := isHermitian_spectral_orth hM.isHermitian
  set U : Matrix Idx Idx ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
  set ev : Idx → ℝ := hM.isHermitian.eigenvalues
  have hcM_eq : c • M = U * Matrix.diagonal (fun i => c * ev i) * Uᵀ := by
    have hdiag_smul : c • Matrix.diagonal ev = Matrix.diagonal (fun i => c * ev i) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
    calc
      c • M = c • (U * Matrix.diagonal ev * Uᵀ) := congrArg (fun X => c • X) hspec
      _ = (c • (U * Matrix.diagonal ev)) * Uᵀ := (Matrix.smul_mul c (U * Matrix.diagonal ev) Uᵀ).symm
      _ = (U * (c • Matrix.diagonal ev)) * Uᵀ := by rw [Matrix.mul_smul]
      _ = U * Matrix.diagonal (fun i => c * ev i) * Uᵀ := by rw [hdiag_smul]
  rw [hcM_eq,
    vonNeumannEntropy_conj_orthogonal (isHermitian_diagonal_real _) hUtU,
    vonNeumannEntropy_diagonal, vonNeumannEntropy_of_isHermitian hM.isHermitian]
  have hterm : ∀ i : Idx,
      shannonTerm (c * ev i) =
        c * shannonTerm (ev i) - (ev i * c * Real.log c) / Real.log (2 : ℝ) := by
    intro i
    exact shannonTerm_mul_pos hc (hM.eigenvalues_nonneg i)
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_div]
  have htr : Matrix.trace M = ∑ i : Idx, ev i := by
    simpa [ev] using hM.isHermitian.trace_eq_sum_eigenvalues
  rw [htr, Finset.sum_mul, Finset.sum_mul]

/-! ## Weierstrass polynomial continuity of `vonNeumannEntropy` on bounded PSD cones -/

noncomputable def evalPolyTrace {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (p : Polynomial ℝ) (M : Matrix Idx Idx ℝ) : ℝ :=
  ∑ k ∈ p.support, p.coeff k * Matrix.trace (M ^ k)

theorem continuous_evalPolyTrace {Idx : Type} [Fintype Idx] [DecidableEq Idx] (p : Polynomial ℝ) :
    Continuous (evalPolyTrace p : Matrix Idx Idx ℝ → ℝ) := by
  unfold evalPolyTrace
  refine continuous_finsetSum _ (fun k _ => ?_)
  refine continuous_const.mul ?_
  unfold Matrix.trace Matrix.diag
  exact continuous_finsetSum _ (fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp (continuous_pow k)))

theorem trace_pow_eq_sum_eigenvalues_pow {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {M : Matrix Idx Idx ℝ} (hM : M.IsHermitian) (k : ℕ) :
    Matrix.trace (M ^ k) = ∑ i : Idx, (hM.eigenvalues i) ^ k := by
  obtain ⟨hUtU, hUUt, hspec⟩ := isHermitian_spectral_orth hM
  set U : Matrix Idx Idx ℝ := (hM.eigenvectorUnitary : Matrix Idx Idx ℝ)
  have hpow : ∀ m : ℕ,
      M ^ m = U * Matrix.diagonal (fun i => (hM.eigenvalues i) ^ m) * Uᵀ := by
    intro m
    induction m with
    | zero => simp [hUUt]
    | succ m ih =>
        rw [pow_succ, ih]
        conv_lhs => rhs; rw [hspec]
        have hmid : (U * Matrix.diagonal (fun i => (hM.eigenvalues i) ^ m) * Uᵀ) *
            (U * Matrix.diagonal hM.eigenvalues * Uᵀ) =
            U * (Matrix.diagonal (fun i => (hM.eigenvalues i) ^ m) *
              (Uᵀ * U) * Matrix.diagonal hM.eigenvalues) * Uᵀ := by
          simp only [Matrix.mul_assoc]
        rw [hmid, hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        simp_rw [pow_succ]
  rw [hpow k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
    Matrix.trace_diagonal]

theorem evalPolyTrace_eq_sum_eval_eigenvalues {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (p : Polynomial ℝ) {M : Matrix Idx Idx ℝ} (hM : M.IsHermitian) :
    evalPolyTrace p M = ∑ i : Idx, p.eval (hM.eigenvalues i) := by
  unfold evalPolyTrace
  simp_rw [trace_pow_eq_sum_eigenvalues_pow hM, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]

/-- **Weierstrass Continuity of Finite-Dimensional von Neumann Entropy**. -/
theorem continuousOn_vonNeumannEntropy_posSemidef_bounded
    {Idx : Type} [Fintype Idx] [DecidableEq Idx] {B : ℝ} (_hB : 0 ≤ B) :
    ContinuousOn vonNeumannEntropy
      {M : Matrix Idx Idx ℝ | M.PosSemidef ∧ Matrix.trace M ≤ B} := by
  intro M hM
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  by_cases hempty : Fintype.card Idx = 0
  · refine Filter.Eventually.mono self_mem_nhdsWithin (fun N hN => ?_)
    have : IsEmpty Idx := Fintype.card_eq_zero_iff.mp hempty
    rw [vonNeumannEntropy_of_isHermitian hM.1.isHermitian,
      vonNeumannEntropy_of_isHermitian hN.1.isHermitian]
    simpa using hε
  · have hcard_pos : (0 : ℝ) < (Fintype.card Idx : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hempty
    have hε_part : 0 < ε / ((3 : ℝ) * (Fintype.card Idx : ℝ)) :=
      div_pos hε (mul_pos (by norm_num) hcard_pos)
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 B shannonTerm
      continuous_shannonTerm.continuousOn (ε / ((3 : ℝ) * (Fintype.card Idx : ℝ))) hε_part
    have hpoly_ev : ∀ᶠ N in nhds M,
        dist (evalPolyTrace p N) (evalPolyTrace p M) < ε / (3 : ℝ) :=
      (continuous_evalPolyTrace (Idx := Idx) p).continuousAt.eventually
        (Metric.ball_mem_nhds _ (by linarith))
    filter_upwards [nhdsWithin_le_nhds hpoly_ev, self_mem_nhdsWithin] with N hMN_dist hN
    have heig_mem : ∀ {X : Matrix Idx Idx ℝ} (hX : X.PosSemidef) (_ : Matrix.trace X ≤ B)
        (i : Idx), hX.isHermitian.eigenvalues i ∈ Icc (0 : ℝ) B := by
      intro X hX htrX i
      refine ⟨hX.eigenvalues_nonneg i, ?_⟩
      have hsum_le : hX.isHermitian.eigenvalues i ≤ ∑ j : Idx, hX.isHermitian.eigenvalues j :=
        Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)
      have htr_eq : Matrix.trace X = ∑ j : Idx, hX.isHermitian.eigenvalues j := by
        simpa using hX.isHermitian.trace_eq_sum_eigenvalues
      linarith
    have happrox : ∀ {X : Matrix Idx Idx ℝ} (hX : X.PosSemidef) (htrX : Matrix.trace X ≤ B),
        |evalPolyTrace p X - vonNeumannEntropy X| ≤ ε / (3 : ℝ) := by
      intro X hX htrX
      rw [evalPolyTrace_eq_sum_eval_eigenvalues p hX.isHermitian,
        vonNeumannEntropy_of_isHermitian hX.isHermitian, ← Finset.sum_sub_distrib]
      calc
        |∑ i : Idx, (p.eval (hX.isHermitian.eigenvalues i) -
            shannonTerm (hX.isHermitian.eigenvalues i))|
            ≤ ∑ i : Idx, |p.eval (hX.isHermitian.eigenvalues i) -
                shannonTerm (hX.isHermitian.eigenvalues i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Idx, (ε / ((3 : ℝ) * (Fintype.card Idx : ℝ))) :=
              Finset.sum_le_sum (fun i _ =>
                le_of_lt (hp _ (heig_mem hX htrX i)))
        _ = (Fintype.card Idx : ℝ) * (ε / ((3 : ℝ) * (Fintype.card Idx : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ε / (3 : ℝ) := by
              have hne : (Fintype.card Idx : ℝ) ≠ 0 := ne_of_gt hcard_pos
              field_simp [hne]
    have hM_ap := happrox hM.1 hM.2
    have hN_ap := happrox hN.1 hN.2
    have hMN_poly : |evalPolyTrace p N - evalPolyTrace p M| < ε / (3 : ℝ) := by
      simpa [Real.dist_eq] using hMN_dist
    rw [Real.dist_eq]
    have htri : |vonNeumannEntropy N - vonNeumannEntropy M| ≤
        |evalPolyTrace p N - vonNeumannEntropy N| +
          |evalPolyTrace p N - evalPolyTrace p M| +
          |evalPolyTrace p M - vonNeumannEntropy M| := by
      have hdecomp : vonNeumannEntropy N - vonNeumannEntropy M =
          ((vonNeumannEntropy N - evalPolyTrace p N) +
            (evalPolyTrace p N - evalPolyTrace p M)) +
            (evalPolyTrace p M - vonNeumannEntropy M) := by ring
      calc
        |vonNeumannEntropy N - vonNeumannEntropy M|
            = |((vonNeumannEntropy N - evalPolyTrace p N) +
                (evalPolyTrace p N - evalPolyTrace p M)) +
                (evalPolyTrace p M - vonNeumannEntropy M)| := by rw [hdecomp]
        _ ≤ |(vonNeumannEntropy N - evalPolyTrace p N) +
              (evalPolyTrace p N - evalPolyTrace p M)| +
              |evalPolyTrace p M - vonNeumannEntropy M| := abs_add_le _ _
        _ ≤ |vonNeumannEntropy N - evalPolyTrace p N| +
              |evalPolyTrace p N - evalPolyTrace p M| +
              |evalPolyTrace p M - vonNeumannEntropy M| :=
            add_le_add_left (abs_add_le _ _) _
        _ = |evalPolyTrace p N - vonNeumannEntropy N| +
              |evalPolyTrace p N - evalPolyTrace p M| +
              |evalPolyTrace p M - vonNeumannEntropy M| := by rw [abs_sub_comm]
    linarith

/-! ## Horn–channel square-root pairs, PSD square-root existence, and Klein–Bogoliubov sandwich -/

/-- A real positive-semidefinite square-root pair `(A, B)` representing a real symmetric pair
`(K, L) = (A², B²)` in the orthogonal `O(m)` subfamily of `mathcal{K}_m`. -/
def IsHornChannelSqrtPair {Idx : Type} [Fintype Idx] (A B : Matrix Idx Idx ℝ) : Prop :=
  A.PosSemidef ∧ B.PosSemidef ∧ Matrix.trace (A * A + B * B) = 1

/-- Horn–channel entropy potential `Φ_ch(A², B²) = S(A²) + S(B²) - S(A² + B²)`. -/
noncomputable def hornChannelPhi {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (A B : Matrix Idx Idx ℝ) : ℝ :=
  vonNeumannEntropy (A * A) + vonNeumannEntropy (B * B) - vonNeumannEntropy (A * A + B * B)

/-- Horn–channel overlap statistic `Γ_ch(A², B²) = 2 tr(A B)`. -/
def hornChannelGamma {Idx : Type} [Fintype Idx] (A B : Matrix Idx Idx ℝ) : ℝ :=
  (2 : ℝ) * Matrix.trace (A * B)

/-- Level-`r` real symmetric / orthogonal (`O(r + 1)`) Horn–channel rate exponent `κ_{ch, ℝ}^{[r]}(δ)`
(the real subfamily of Gay–Jeronimo–Liu `arXiv:2608.20287`, §8 after Eq. (103) & Definition 9.1),
taking the infimum over `(r + 1) × (r + 1)` real PSD pairs with `Γ_ch > 1 - 2 δ`. -/
noncomputable def hornChannelExponent (r : ℕ) (δ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
    IsHornChannelSqrtPair A B ∧ 1 - (2 : ℝ) * δ < hornChannelGamma A B ∧
      v = hornChannelPhi A B}

theorem posSemidef_sq_of_isHermitian {Idx : Type} [Fintype Idx]
    {A : Matrix Idx Idx ℝ} (hA : A.IsHermitian) : (A * A).PosSemidef := by
  have hAt : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
  have hconj : Aᴴ * A = A * A := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, hAt]
  rw [← hconj]
  exact Matrix.posSemidef_conjTranspose_mul_self A

/-- Every real positive-semidefinite matrix `K` admits a real positive-semidefinite square root. -/
theorem posSemidef_exists_sqrt {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {K : Matrix Idx Idx ℝ} (hK : K.PosSemidef) :
    ∃ A : Matrix Idx Idx ℝ, A.PosSemidef ∧ A * A = K := by
  obtain ⟨hUtU, _, hspec⟩ := isHermitian_spectral_orth hK.isHermitian
  set U : Matrix Idx Idx ℝ := (hK.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
  let d : Idx → ℝ := fun i => Real.sqrt (hK.isHermitian.eigenvalues i)
  let A : Matrix Idx Idx ℝ := U * Matrix.diagonal d * Uᵀ
  refine ⟨A, ?_, ?_⟩
  · have hD_psd : (Matrix.diagonal d).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => Real.sqrt_nonneg _)
    have hconj : A = U * Matrix.diagonal d * Uᴴ := by
      simp [A, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hconj]
    exact hD_psd.mul_mul_conjTranspose_same U
  · dsimp [A]
    have hmid : (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) =
        U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    have hdsq : (fun i => d i * d i) = hK.isHermitian.eigenvalues := by
      ext i
      dsimp [d]
      exact Real.mul_self_sqrt (hK.eigenvalues_nonneg i)
    rw [hdsq, ← hspec]

noncomputable def spectralLogMat {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {Y : Matrix Idx Idx ℝ} (hY : Y.PosDef) : Matrix Idx Idx ℝ :=
  let U : Matrix Idx Idx ℝ := (hY.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
  U * Matrix.diagonal (fun j => Real.log (hY.isHermitian.eigenvalues j)) * Uᵀ

noncomputable def spectralInvMat {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {Y : Matrix Idx Idx ℝ} (hY : Y.PosDef) : Matrix Idx Idx ℝ :=
  let U : Matrix Idx Idx ℝ := (hY.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
  U * Matrix.diagonal (fun j => (hY.isHermitian.eigenvalues j)⁻¹) * Uᵀ

theorem spectralInvMat_mul_self {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {Y : Matrix Idx Idx ℝ} (hY : Y.PosDef) :
    spectralInvMat hY * Y = 1 ∧ Y * spectralInvMat hY = 1 := by
  obtain ⟨hUtU, hUUt, hspec⟩ := isHermitian_spectral_orth hY.isHermitian
  set U : Matrix Idx Idx ℝ := (hY.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
  have hinv_diag : (fun j => (hY.isHermitian.eigenvalues j)⁻¹ * hY.isHermitian.eigenvalues j) =
      fun _ => (1 : ℝ) := by
    ext j; exact inv_mul_cancel₀ (ne_of_gt (hY.eigenvalues_pos j))
  have hdiag_inv : (fun j => hY.isHermitian.eigenvalues j * (hY.isHermitian.eigenvalues j)⁻¹) =
      fun _ => (1 : ℝ) := by
    ext j; exact mul_inv_cancel₀ (ne_of_gt (hY.eigenvalues_pos j))
  constructor
  · unfold spectralInvMat
    conv_lhs => rhs; rw [hspec]
    have hmid : (U * Matrix.diagonal (fun j => (hY.isHermitian.eigenvalues j)⁻¹) * Uᵀ) *
        (U * Matrix.diagonal hY.isHermitian.eigenvalues * Uᵀ) =
        U * (Matrix.diagonal (fun j => (hY.isHermitian.eigenvalues j)⁻¹) *
          (Uᵀ * U) * Matrix.diagonal hY.isHermitian.eigenvalues) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hinv_diag, Matrix.diagonal_one,
      Matrix.mul_one, hUUt]
  · unfold spectralInvMat
    conv_lhs => lhs; rw [hspec]
    have hmid : (U * Matrix.diagonal hY.isHermitian.eigenvalues * Uᵀ) *
        (U * Matrix.diagonal (fun j => (hY.isHermitian.eigenvalues j)⁻¹) * Uᵀ) =
        U * (Matrix.diagonal hY.isHermitian.eigenvalues * (Uᵀ * U) *
          Matrix.diagonal (fun j => (hY.isHermitian.eigenvalues j)⁻¹)) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hdiag_inv, Matrix.diagonal_one,
      Matrix.mul_one, hUUt]

/-- **Klein–Bogoliubov Relative-Entropy Quadratic Sandwich**. -/
theorem klein_bogoliubov_relative_entropy_bounds {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {X Y : Matrix Idx Idx ℝ} (hX : X.PosSemidef) (hY : Y.PosDef) :
    Matrix.trace (X - Y) ≤
      -(Real.log (2 : ℝ) * vonNeumannEntropy X) - Matrix.trace (X * spectralLogMat hY) ∧
    -(Real.log (2 : ℝ) * vonNeumannEntropy X) - Matrix.trace (X * spectralLogMat hY) ≤
      Matrix.trace (X * spectralInvMat hY * X) - Matrix.trace X := by
  obtain ⟨hUXt, hUXu, hXspec⟩ := isHermitian_spectral_orth hX.isHermitian
  obtain ⟨hUYt, hUYu, _⟩ := isHermitian_spectral_orth hY.isHermitian
  set UX : Matrix Idx Idx ℝ := (hX.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
  set UY : Matrix Idx Idx ℝ := (hY.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
  set W : Matrix Idx Idx ℝ := UXᵀ * UY
  have hW_row : ∀ i : Idx, (∑ j : Idx, (W i j) ^ 2) = 1 := by
    intro i
    have hWWt : W * Wᵀ = 1 := by
      dsimp [W]
      calc
        UXᵀ * UY * (UXᵀ * UY)ᵀ = UXᵀ * (UY * UYᵀ) * UX := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUYu, Matrix.mul_one, hUXt]
    have hentry := congrFun (congrFun hWWt i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hentry
  have hW_col : ∀ j : Idx, (∑ i : Idx, (W i j) ^ 2) = 1 := by
    intro j
    have hWtW : Wᵀ * W = 1 := by
      dsimp [W]
      calc
        (UXᵀ * UY)ᵀ * (UXᵀ * UY) = UYᵀ * (UX * UXᵀ) * UY := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUXu, Matrix.mul_one, hUYt]
    have hentry := congrFun (congrFun hWtW j) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hentry
  set α := hX.isHermitian.eigenvalues
  set β := hY.isHermitian.eigenvalues
  have htrace_orth : ∀ (dA dB : Idx → ℝ),
      Matrix.trace ((UX * Matrix.diagonal dA * UXᵀ) * (UY * Matrix.diagonal dB * UYᵀ)) =
        ∑ i : Idx, ∑ j : Idx, (W i j) ^ 2 * dA i * dB j := by
    intro dA dB
    have hcyc : Matrix.trace ((UX * Matrix.diagonal dA * UXᵀ) * (UY * Matrix.diagonal dB * UYᵀ)) =
        Matrix.trace (Matrix.diagonal dA * W * Matrix.diagonal dB * Wᵀ) := by
      rw [Matrix.trace_mul_comm]
      dsimp [W]
      have hassoc : (UY * Matrix.diagonal dB * UYᵀ) * (UX * Matrix.diagonal dA * UXᵀ) =
          UY * (Matrix.diagonal dB * (UYᵀ * UX) * Matrix.diagonal dA * UXᵀ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm]
      have hassocB : (Matrix.diagonal dB * (UYᵀ * UX) * Matrix.diagonal dA * UXᵀ) * UY =
          (Matrix.diagonal dB * (UXᵀ * UY)ᵀ) * (Matrix.diagonal dA * (UXᵀ * UY)) := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hassocB, Matrix.trace_mul_comm]
      simp [Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hinner : ∀ j : Idx,
        (∑ k : Idx, (∑ l : Idx, (if i = l then dA i else 0) * W l k) *
          (if k = j then dB k else 0)) * W i j = (W i j) ^ 2 * dA i * dB j := by
      intro j
      simp [sq]; ring
    exact Finset.sum_congr rfl (fun j _ => hinner j)
  have htr_XlogY : Matrix.trace (X * spectralLogMat hY) =
      ∑ i : Idx, ∑ j : Idx, (W i j) ^ 2 * α i * Real.log (β j) := by
    have hprod_eq : X * spectralLogMat hY =
        (UX * Matrix.diagonal α * UXᵀ) *
          (UY * Matrix.diagonal (fun j => Real.log (β j)) * UYᵀ) := by
      rw [← hXspec]; rfl
    rw [hprod_eq]
    exact htrace_orth α (fun j => Real.log (β j))
  have hX_sq : X * X = UX * Matrix.diagonal (fun i => (α i) ^ 2) * UXᵀ := by
    conv_lhs => rw [hXspec]
    have hmid : (UX * Matrix.diagonal α * UXᵀ) * (UX * Matrix.diagonal α * UXᵀ) =
        UX * (Matrix.diagonal α * (UXᵀ * UX) * Matrix.diagonal α) * UXᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hUXt, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    simp_rw [sq]
  have htr_XinvYX : Matrix.trace (X * spectralInvMat hY * X) =
      ∑ i : Idx, ∑ j : Idx, (W i j) ^ 2 * ((α i) ^ 2 / β j) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hX_sq]
    unfold spectralInvMat
    rw [htrace_orth (fun i => (α i) ^ 2) (fun j => (β j)⁻¹)]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hS_X : -(Real.log (2 : ℝ) * vonNeumannEntropy X) =
      ∑ i : Idx, ∑ j : Idx, (W i j) ^ 2 * (α i * Real.log (α i)) := by
    rw [vonNeumannEntropy_of_isHermitian hX.isHermitian]
    unfold shannonTerm
    have hlog_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [Finset.mul_sum]
    have hsimp : -(∑ i : Idx, Real.log (2 : ℝ) * (-(α i * Real.log (α i)) / Real.log (2 : ℝ))) =
        ∑ i : Idx, α i * Real.log (α i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      field_simp [hlog_ne]
    rw [hsimp]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul, hW_row i, one_mul]
  have htrX : Matrix.trace X = ∑ i : Idx, ∑ j : Idx, (W i j) ^ 2 * α i := by
    have htr_a : Matrix.trace X = ∑ i : Idx, α i := by
      simpa using hX.isHermitian.trace_eq_sum_eigenvalues
    rw [htr_a]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul, hW_row i, one_mul]
  have htrY : Matrix.trace Y = ∑ i : Idx, ∑ j : Idx, (W i j) ^ 2 * β j := by
    have htr_b : Matrix.trace Y = ∑ j : Idx, β j := by
      simpa using hY.isHermitian.trace_eq_sum_eigenvalues
    rw [htr_b, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_mul, hW_col j, one_mul]
  rw [hS_X, htr_XlogY, htr_XinvYX, Matrix.trace_sub, htrX, htrY]
  simp_rw [← Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    have hα_nn : 0 ≤ α i := hX.eigenvalues_nonneg i
    have hβ_pos : 0 < β j := hY.eigenvalues_pos j
    rcases eq_or_lt_of_le hα_nn with hα_zero | hα_pos
    · rw [← hα_zero]; simp
      exact mul_nonneg (sq_nonneg _) (le_of_lt hβ_pos)
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hβ_pos hα_pos)
      rw [Real.log_div (ne_of_gt hβ_pos) (ne_of_gt hα_pos)] at hlog
      have hmul : α i * (Real.log (β j) - Real.log (α i)) ≤ α i * (β j / α i - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hα_pos)
      have hcancel : α i * (β j / α i - 1) = β j - α i := by
        field_simp [ne_of_gt hα_pos]
      rw [hcancel] at hmul
      have hw_nn : 0 ≤ (W i j) ^ 2 := sq_nonneg _
      nlinarith
  · refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    have hα_nn : 0 ≤ α i := hX.eigenvalues_nonneg i
    have hβ_pos : 0 < β j := hY.eigenvalues_pos j
    rcases eq_or_lt_of_le hα_nn with hα_zero | hα_pos
    · rw [← hα_zero]; simp
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hα_pos hβ_pos)
      rw [Real.log_div (ne_of_gt hα_pos) (ne_of_gt hβ_pos)] at hlog
      have hmul : α i * (Real.log (α i) - Real.log (β j)) ≤ α i * (α i / β j - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hα_pos)
      have hcancel : α i * (α i / β j - 1) = (α i) ^ 2 / β j - α i := by
        field_simp [ne_of_gt hβ_pos]
      rw [hcancel] at hmul
      have hw_nn : 0 ≤ (W i j) ^ 2 := sq_nonneg _
      nlinarith

theorem klein_bogoliubov_equal_trace_sandwich {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {X Y : Matrix Idx Idx ℝ} (hX : X.PosSemidef) (hY : Y.PosDef)
    (htr : Matrix.trace X = Matrix.trace Y) :
    -(Matrix.trace ((X - Y) * spectralInvMat hY * (X - Y)) / Real.log (2 : ℝ)) ≤
      vonNeumannEntropy X - vonNeumannEntropy Y +
        Matrix.trace ((X - Y) * spectralLogMat hY) / Real.log (2 : ℝ) ∧
    vonNeumannEntropy X - vonNeumannEntropy Y +
        Matrix.trace ((X - Y) * spectralLogMat hY) / Real.log (2 : ℝ) ≤ 0 := by
  obtain ⟨hlb, hub⟩ := klein_bogoliubov_relative_entropy_bounds hX hY
  have htr_diff : Matrix.trace (X - Y) = 0 := by rw [Matrix.trace_sub, htr, sub_self]
  rw [htr_diff] at hlb
  have hYlogY : Matrix.trace (Y * spectralLogMat hY) =
      -(Real.log (2 : ℝ) * vonNeumannEntropy Y) := by
    obtain ⟨hUYt, _, hYspec⟩ := isHermitian_spectral_orth hY.isHermitian
    set UY : Matrix Idx Idx ℝ := (hY.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
    have hprod_eq : Y * spectralLogMat hY =
        (UY * Matrix.diagonal hY.isHermitian.eigenvalues * UYᵀ) *
          (UY * Matrix.diagonal (fun j => Real.log (hY.isHermitian.eigenvalues j)) * UYᵀ) := by
      rw [← hYspec]; rfl
    rw [hprod_eq]
    have hmid : (UY * Matrix.diagonal hY.isHermitian.eigenvalues * UYᵀ) *
        (UY * Matrix.diagonal (fun j => Real.log (hY.isHermitian.eigenvalues j)) * UYᵀ) =
        UY * (Matrix.diagonal hY.isHermitian.eigenvalues * (UYᵀ * UY) *
          Matrix.diagonal (fun j => Real.log (hY.isHermitian.eigenvalues j))) * UYᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hUYt, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, hUYt, Matrix.one_mul, Matrix.trace_diagonal]
    rw [vonNeumannEntropy_of_isHermitian hY.isHermitian]
    unfold shannonTerm
    have hlog_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    field_simp [hlog_ne]
  have hXlogY : Matrix.trace (X * spectralLogMat hY) =
      -(Real.log (2 : ℝ) * vonNeumannEntropy Y) +
        Matrix.trace ((X - Y) * spectralLogMat hY) := by
    rw [Matrix.sub_mul, Matrix.trace_sub, hYlogY]
    ring
  have hquad : Matrix.trace ((X - Y) * spectralInvMat hY * (X - Y)) =
      Matrix.trace (X * spectralInvMat hY * X) - Matrix.trace X := by
    obtain ⟨hinvL, hinvR⟩ := spectralInvMat_mul_self hY
    have hexp : (X - Y) * spectralInvMat hY * (X - Y) =
        X * spectralInvMat hY * X - Y * spectralInvMat hY * X -
          X * (spectralInvMat hY * Y) + Y * spectralInvMat hY * Y := by
      simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [hexp, hinvR, Matrix.one_mul, hinvL, Matrix.mul_one, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    linarith
  rw [hXlogY] at hlb hub
  rw [← hquad] at hub
  have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt hlog_pos
  set lhsVal := vonNeumannEntropy X - vonNeumannEntropy Y +
    Matrix.trace ((X - Y) * spectralLogMat hY) / Real.log (2 : ℝ)
  have hlin_id : -(Real.log (2 : ℝ) * vonNeumannEntropy X) -
      (-(Real.log (2 : ℝ) * vonNeumannEntropy Y) + Matrix.trace ((X - Y) * spectralLogMat hY)) =
      -(Real.log (2 : ℝ) * lhsVal) := by
    dsimp [lhsVal]
    field_simp [hlog_ne]
    ring
  rw [hlin_id] at hlb hub
  constructor
  · have hdiv : -(Real.log (2 : ℝ) * lhsVal) / Real.log (2 : ℝ) ≤
        Matrix.trace ((X - Y) * spectralInvMat hY * (X - Y)) / Real.log (2 : ℝ) :=
      div_le_div_of_nonneg_right hub (le_of_lt hlog_pos)
    have hcancel : -(Real.log (2 : ℝ) * lhsVal) / Real.log (2 : ℝ) = -lhsVal := by
      field_simp [hlog_ne]
    rw [hcancel] at hdiv
    linarith
  · have hdiv : 0 ≤ -(Real.log (2 : ℝ) * lhsVal) / Real.log (2 : ℝ) := by
      simpa using div_le_div_of_nonneg_right hlb (le_of_lt hlog_pos)
    have hcancel : -(Real.log (2 : ℝ) * lhsVal) / Real.log (2 : ℝ) = -lhsVal := by
      field_simp [hlog_ne]
    rw [hcancel] at hdiv
    linarith

/-! ## Compactness attainment, coherence boost, and base/monotonicity of `hornChannelExponent` -/

/-- Closed feasible set of `(r + 1) × (r + 1)` square-root pairs with `Γ_ch(A², B²) ≥ 1 - 2 δ`. -/
def closedHornFeasible (r : ℕ) (δ : ℝ) :
    Set (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ × Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :=
  {p | IsHornChannelSqrtPair p.1 p.2 ∧ 1 - (2 : ℝ) * δ ≤ hornChannelGamma p.1 p.2}

theorem entry_sq_le_trace_sq_of_isHermitian {Idx : Type} [Fintype Idx]
    {A : Matrix Idx Idx ℝ} (hA : A.IsHermitian) (i j : Idx) :
    (A i j) ^ 2 ≤ Matrix.trace (A * A) := by
  have hAt : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
  have hdiag : (A * A) i i = ∑ k : Idx, (A i k) ^ 2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Matrix.transpose_apply A k i, hAt, sq]
  have hrow : (A i j) ^ 2 ≤ (A * A) i i := by
    rw [hdiag]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
  have hcol : (A * A) i i ≤ Matrix.trace (A * A) := by
    have htr_def : Matrix.trace (A * A) = ∑ i' : Idx, (A * A) i' i' := rfl
    rw [htr_def]
    refine Finset.single_le_sum (f := fun i' : Idx => (A * A) i' i')
      (fun i' _ => ?_) (Finset.mem_univ i)
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg (fun k _ => ?_)
    rw [← Matrix.transpose_apply A k i', hAt]
    exact mul_self_nonneg (A k i')
  exact le_trans hrow hcol

theorem isClosed_posSemidef_set (Idx : Type) [Fintype Idx] :
    IsClosed {M : Matrix Idx Idx ℝ | M.PosSemidef} := by
  have heq : {M : Matrix Idx Idx ℝ | M.PosSemidef} =
      {M | Mᵀ = M} ∩ ⋂ x : Idx → ℝ, {M | 0 ≤ dotProduct x (M *ᵥ x)} := by
    ext M
    change M.PosSemidef ↔ Mᵀ = M ∧ M ∈ ⋂ x : Idx → ℝ, {N | 0 ≤ dotProduct x (N *ᵥ x)}
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, Set.mem_iInter]
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [heq]
  refine IsClosed.inter (isClosed_eq continuous_id.matrix_transpose continuous_id) ?_
  refine isClosed_iInter (fun x => isClosed_le continuous_const ?_)
  have hfn : (fun M : Matrix Idx Idx ℝ => dotProduct x (M *ᵥ x)) =
      fun M => ∑ i : Idx, x i * (∑ j : Idx, M i j * x j) := rfl
  rw [hfn]
  refine continuous_finsetSum _ (fun i _ => continuous_const.mul ?_)
  refine continuous_finsetSum _ (fun j _ => ?_)
  have hij : Continuous (fun M : Matrix Idx Idx ℝ => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact hij.mul continuous_const

theorem isCompact_closedHornFeasible (r : ℕ) (δ : ℝ) :
    IsCompact (closedHornFeasible r δ) := by
  let matBox : Set (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Icc (-1 : ℝ) 1))
  have hbox_compact : IsCompact (matBox ×ˢ matBox) := by
    have hm : IsCompact matBox :=
      isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
    exact hm.prod hm
  refine hbox_compact.of_isClosed_subset ?_ ?_
  · unfold closedHornFeasible IsHornChannelSqrtPair hornChannelGamma
    have hpsdA : IsClosed {p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ×
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ | p.1.PosSemidef} :=
      (isClosed_posSemidef_set _).preimage continuous_fst
    have hpsdB : IsClosed {p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ×
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ | p.2.PosSemidef} :=
      (isClosed_posSemidef_set _).preimage continuous_snd
    have htr_cont : Continuous (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ => Matrix.trace M) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (continuous_apply i))
    have htr_eq : IsClosed {p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ×
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ | Matrix.trace (p.1 * p.1 + p.2 * p.2) = 1} :=
      isClosed_eq (htr_cont.comp ((continuous_fst.mul continuous_fst).add
        (continuous_snd.mul continuous_snd))) continuous_const
    have hgam_le : IsClosed {p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ×
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ |
        1 - (2 : ℝ) * δ ≤ (2 : ℝ) * Matrix.trace (p.1 * p.2)} :=
      isClosed_le continuous_const
        (continuous_const.mul (htr_cont.comp (continuous_fst.mul continuous_snd)))
    exact (hpsdA.inter (hpsdB.inter htr_eq)).inter hgam_le
  · rintro ⟨A, B⟩ ⟨⟨hA, hB, htr⟩, _⟩
    rw [Matrix.trace_add] at htr
    have htrA_nn : 0 ≤ Matrix.trace (A * A) := by
      have hsq := posSemidef_sq_of_isHermitian hA.isHermitian
      rw [show Matrix.trace (A * A) = ∑ i, hsq.isHermitian.eigenvalues i by
        simpa using hsq.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_nonneg (fun i _ => hsq.eigenvalues_nonneg i)
    have htrB_nn : 0 ≤ Matrix.trace (B * B) := by
      have hsq := posSemidef_sq_of_isHermitian hB.isHermitian
      rw [show Matrix.trace (B * B) = ∑ i, hsq.isHermitian.eigenvalues i by
        simpa using hsq.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_nonneg (fun i _ => hsq.eigenvalues_nonneg i)
    refine ⟨fun i _ j _ => ?_, fun i _ j _ => ?_⟩
    · have hsq : (A i j) ^ 2 ≤ 1 :=
        le_trans (entry_sq_le_trace_sq_of_isHermitian hA.isHermitian i j) (by linarith)
      exact abs_le.mp (by simpa using Real.sqrt_le_sqrt hsq)
    · have hsq : (B i j) ^ 2 ≤ 1 :=
        le_trans (entry_sq_le_trace_sq_of_isHermitian hB.isHermitian i j) (by linarith)
      exact abs_le.mp (by simpa using Real.sqrt_le_sqrt hsq)

theorem trace_sq_nonneg_of_isHermitian {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {A : Matrix Idx Idx ℝ} (hA : A.IsHermitian) :
    0 ≤ Matrix.trace (A * A) := by
  have hsq := posSemidef_sq_of_isHermitian hA
  rw [show Matrix.trace (A * A) = ∑ i, hsq.isHermitian.eigenvalues i by
    simpa using hsq.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_nonneg (fun i _ => hsq.eigenvalues_nonneg i)

theorem hornChannelGamma_le_one {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {A B : Matrix Idx Idx ℝ} (hpair : IsHornChannelSqrtPair A B) :
    hornChannelGamma A B ≤ 1 := by
  rcases hpair with ⟨hA, hB, htr⟩
  have hdiff_herm : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
  have hnn : 0 ≤ Matrix.trace ((A - B) * (A - B)) :=
    trace_sq_nonneg_of_isHermitian hdiff_herm
  have hexp : Matrix.trace ((A - B) * (A - B)) = 1 - hornChannelGamma A B := by
    have hmul : (A - B) * (A - B) = (A * A + B * B) - A * B - B * A := by
      simp [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hmul, Matrix.trace_sub, Matrix.trace_sub, htr, Matrix.trace_mul_comm B A]
    unfold hornChannelGamma
    ring
  linarith

theorem continuousOn_hornChannelPhi_closedHornFeasible (r : ℕ) (δ : ℝ) :
    ContinuousOn
      (fun p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ × Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ =>
        hornChannelPhi p.1 p.2)
      (closedHornFeasible r δ) := by
  let cone1 : Set (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :=
    {M | M.PosSemidef ∧ Matrix.trace M ≤ 1}
  have hS_cont : ContinuousOn vonNeumannEntropy cone1 :=
    continuousOn_vonNeumannEntropy_posSemidef_bounded (Idx := Fin (r + 1)) zero_le_one
  have hmapA : MapsTo (fun p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ×
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ => p.1 * p.1) (closedHornFeasible r δ) cone1 := by
    rintro ⟨A, B⟩ ⟨⟨hA, hB, htr⟩, _⟩
    rw [Matrix.trace_add] at htr
    have htrB := trace_sq_nonneg_of_isHermitian hB.isHermitian
    exact ⟨posSemidef_sq_of_isHermitian hA.isHermitian, by linarith⟩
  have hmapB : MapsTo (fun p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ×
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ => p.2 * p.2) (closedHornFeasible r δ) cone1 := by
    rintro ⟨A, B⟩ ⟨⟨hA, hB, htr⟩, _⟩
    rw [Matrix.trace_add] at htr
    have htrA := trace_sq_nonneg_of_isHermitian hA.isHermitian
    exact ⟨posSemidef_sq_of_isHermitian hB.isHermitian, by linarith⟩
  have hmapG : MapsTo (fun p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ×
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ => p.1 * p.1 + p.2 * p.2)
      (closedHornFeasible r δ) cone1 := by
    rintro ⟨A, B⟩ ⟨⟨hA, hB, htr⟩, _⟩
    exact ⟨(posSemidef_sq_of_isHermitian hA.isHermitian).add
      (posSemidef_sq_of_isHermitian hB.isHermitian), le_of_eq htr⟩
  have hA_cont : ContinuousOn (fun p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ×
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ => vonNeumannEntropy (p.1 * p.1))
      (closedHornFeasible r δ) :=
    hS_cont.comp (continuous_fst.mul continuous_fst).continuousOn hmapA
  have hB_cont : ContinuousOn (fun p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ×
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ => vonNeumannEntropy (p.2 * p.2))
      (closedHornFeasible r δ) :=
    hS_cont.comp (continuous_snd.mul continuous_snd).continuousOn hmapB
  have hG_cont : ContinuousOn (fun p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ×
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ => vonNeumannEntropy (p.1 * p.1 + p.2 * p.2))
      (closedHornFeasible r δ) :=
    hS_cont.comp ((continuous_fst.mul continuous_fst).add
      (continuous_snd.mul continuous_snd)).continuousOn hmapG
  exact (hA_cont.add hB_cont).sub hG_cont

theorem exists_openHornFeasible_sample (r : ℕ) {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      IsHornChannelSqrtPair A B ∧ 1 - (2 : ℝ) * δ < hornChannelGamma A B := by
  let d : Fin (r + 1) → ℝ := fun i => if i = 0 then Real.sqrt ((1 : ℝ) / (2 : ℝ)) else 0
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.diagonal d
  have hA_psd : A.PosSemidef := by
    refine Matrix.PosSemidef.diagonal (fun i => ?_)
    dsimp [d]
    split_ifs <;> positivity
  have hAsq : A * A = Matrix.diagonal (fun i : Fin (r + 1) => if i = 0 then (1 : ℝ) / (2 : ℝ) else 0) := by
    dsimp [A]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; dsimp [d]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact Real.mul_self_sqrt (by positivity)
    · simp [hi]
  have htrAsq : Matrix.trace (A * A) = (1 : ℝ) / (2 : ℝ) := by
    rw [hAsq, Matrix.trace_diagonal]
    simp
  refine ⟨A, A, ⟨hA_psd, hA_psd, ?_⟩, ?_⟩
  · rw [Matrix.trace_add, htrAsq]; norm_num
  · unfold hornChannelGamma
    rw [htrAsq]
    linarith

theorem coherenceBoost_open_feasible {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {A B : Matrix Idx Idx ℝ} (hpair : IsHornChannelSqrtPair A B)
    {t : ℝ} (ht_pos : 0 < t) (hγ_gt : -1 < hornChannelGamma A B)
    (hγ_lt : hornChannelGamma A B < 1) :
    let Nt : ℝ := 1 + t ^ 2 + (2 : ℝ) * t * hornChannelGamma A B
    let sc : ℝ := (Real.sqrt Nt)⁻¹
    0 < Nt ∧
      IsHornChannelSqrtPair (sc • (A + t • B)) (sc • (B + t • A)) ∧
      hornChannelGamma A B < hornChannelGamma (sc • (A + t • B)) (sc • (B + t • A)) := by
  intro Nt sc
  rcases hpair with ⟨hA_psd, hB_psd, htrAB⟩
  set γ : ℝ := hornChannelGamma A B
  have hNt_pos : 0 < Nt := by
    dsimp [Nt]
    have hsq : 0 ≤ (1 - t) ^ 2 := sq_nonneg (1 - t)
    have hsum : 1 + t ^ 2 + (2 : ℝ) * t * γ = (1 - t) ^ 2 + (2 : ℝ) * t * (1 + γ) := by ring
    rw [hsum]
    have hpos2 : 0 < (2 : ℝ) * t * (1 + γ) :=
      mul_pos (mul_pos (by norm_num) ht_pos) (by linarith)
    linarith
  have hsc_pos : 0 < sc := inv_pos.mpr (Real.sqrt_pos.mpr hNt_pos)
  have hsc_sq : sc ^ 2 = Nt⁻¹ := by
    dsimp [sc]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hNt_pos)]
  have hAt_psd : (sc • (A + t • B)).PosSemidef :=
    (hA_psd.add (hB_psd.smul (le_of_lt ht_pos))).smul (le_of_lt hsc_pos)
  have hBt_psd : (sc • (B + t • A)).PosSemidef :=
    (hB_psd.add (hA_psd.smul (le_of_lt ht_pos))).smul (le_of_lt hsc_pos)
  have htr_unscaled :
      Matrix.trace ((A + t • B) * (A + t • B) + (B + t • A) * (B + t • A)) = Nt := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_add] at htrAB
    have hB_tr : Matrix.trace (B * B) = 1 - Matrix.trace (A * A) := by linarith
    have hAB_tr : Matrix.trace (A * B) = γ / (2 : ℝ) := by dsimp [γ, hornChannelGamma]; ring
    rw [Matrix.trace_mul_comm B A, hB_tr, hAB_tr]
    dsimp [Nt, γ]
    ring
  have htr_scaled :
      Matrix.trace ((sc • (A + t • B)) * (sc • (A + t • B)) +
        (sc • (B + t • A)) * (sc • (B + t • A))) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← smul_add,
      Matrix.trace_smul, htr_unscaled, smul_eq_mul, hsc_sq]
    exact inv_mul_cancel₀ (ne_of_gt hNt_pos)
  have hgam_unscaled :
      (2 : ℝ) * Matrix.trace ((A + t • B) * (B + t • A)) = (1 + t ^ 2) * γ + (2 : ℝ) * t := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_add] at htrAB
    have hB_tr : Matrix.trace (B * B) = 1 - Matrix.trace (A * A) := by linarith
    have hAB_tr : Matrix.trace (A * B) = γ / (2 : ℝ) := by dsimp [γ, hornChannelGamma]; ring
    rw [Matrix.trace_mul_comm B A, hB_tr, hAB_tr]
    ring
  have hgam_scaled :
      γ < hornChannelGamma (sc • (A + t • B)) (sc • (B + t • A)) := by
    unfold hornChannelGamma
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.trace_smul,
      smul_eq_mul, hsc_sq]
    have hrew : (2 : ℝ) * (Nt⁻¹ * Matrix.trace ((A + t • B) * (B + t • A))) =
        ((2 : ℝ) * Matrix.trace ((A + t • B) * (B + t • A))) / Nt := by ring
    rw [hrew, hgam_unscaled, lt_div_iff₀ hNt_pos]
    dsimp [Nt]
    have hdiff : ((1 + t ^ 2) * γ + (2 : ℝ) * t) - γ * (1 + t ^ 2 + (2 : ℝ) * t * γ) =
        (2 : ℝ) * t * ((1 - γ) * (1 + γ)) := by ring
    have hpos : 0 < (2 : ℝ) * t * ((1 - γ) * (1 + γ)) :=
      mul_pos (mul_pos (by norm_num) ht_pos) (mul_pos (by linarith) (by linarith))
    linarith
  exact ⟨hNt_pos, ⟨hAt_psd, hBt_psd, htr_scaled⟩, hgam_scaled⟩

/-- **Compactness Attainment Theorem for `hornChannelExponent`**.
For every `r ≥ 0` and `δ ∈ (0, 1/2)`, the infimum defining `κ_ch^{[r]}(δ)` over the open overlap
region `Γ_ch > 1 - 2 δ` coincides with the minimum of `Φ_ch` over the compact closed feasible set
`closedHornFeasible r δ`, and is attained by a global minimizer `(A*, B*)`. -/
theorem exists_hornChannel_global_minimizer (r : ℕ) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ)) :
    ∃ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      (A, B) ∈ closedHornFeasible r δ ∧
      hornChannelPhi A B = hornChannelExponent r δ ∧
      ∀ A' B' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
        (A', B') ∈ closedHornFeasible r δ → hornChannelExponent r δ ≤ hornChannelPhi A' B' := by
  let openVals : Set ℝ := {v : ℝ | ∃ A' B' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
    IsHornChannelSqrtPair A' B' ∧ 1 - (2 : ℝ) * δ < hornChannelGamma A' B' ∧
      v = hornChannelPhi A' B'}
  obtain ⟨A0, B0, hpair0, hgam0⟩ := exists_openHornFeasible_sample r hδ_pos
  have hne_closed : (closedHornFeasible r δ).Nonempty :=
    ⟨(A0, B0), hpair0, le_of_lt hgam0⟩
  have hne_open : openVals.Nonempty := ⟨hornChannelPhi A0 B0, A0, B0, hpair0, hgam0, rfl⟩
  obtain ⟨⟨A, B⟩, hAB_mem, hAB_min⟩ :=
    (isCompact_closedHornFeasible r δ).exists_isMinOn hne_closed
      (continuousOn_hornChannelPhi_closedHornFeasible r δ)
  have hmin_closed : ∀ A' B', (A', B') ∈ closedHornFeasible r δ →
      hornChannelPhi A B ≤ hornChannelPhi A' B' := by
    intro A' B' hmem
    exact hAB_min hmem
  have hbdd : BddBelow openVals := by
    refine ⟨hornChannelPhi A B, ?_⟩
    rintro v ⟨A', B', hpair', hgam', rfl⟩
    exact hmin_closed A' B' ⟨hpair', le_of_lt hgam'⟩
  have hle_inf : hornChannelPhi A B ≤ hornChannelExponent r δ := by
    unfold hornChannelExponent
    refine le_csInf hne_open ?_
    rintro v ⟨A', B', hpair', hgam', rfl⟩
    exact hmin_closed A' B' ⟨hpair', le_of_lt hgam'⟩
  have hinf_le : hornChannelExponent r δ ≤ hornChannelPhi A B := by
    rcases lt_or_eq_of_le hAB_mem.2 with hstrict | heq_gam
    · unfold hornChannelExponent
      exact csInf_le hbdd ⟨A, B, hAB_mem.1, hstrict, rfl⟩
    · set γ := hornChannelGamma A B
      have hγ_eq : γ = 1 - (2 : ℝ) * δ := heq_gam.symm
      have hγ_lt_one : γ < 1 := by linarith
      have hγ_gt_neg_one : -1 < γ := by linarith
      refine le_of_forall_pos_lt_add (fun ε hε => ?_)
      let Nt : ℝ → ℝ := fun t => 1 + t ^ 2 + (2 : ℝ) * t * γ
      have hNt_zero : Nt 0 = 1 := by simp [Nt]
      have hNt_cont : Continuous Nt :=
        ((continuous_const.add (continuous_pow 2)).add
          ((continuous_const.mul continuous_id).mul continuous_const))
      let sc : ℝ → ℝ := fun t => (Real.sqrt (Nt t))⁻¹
      have hsc_cont : ContinuousAt sc 0 := by
        refine ContinuousAt.inv₀ (Real.continuous_sqrt.continuousAt.comp hNt_cont.continuousAt) ?_
        rw [hNt_zero, Real.sqrt_one]; exact one_ne_zero
      let path : ℝ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ ×
          Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
        fun t => (sc t • (A + t • B), sc t • (B + t • A))
      have hpath_zero : path 0 = (A, B) := by
        simp [path, sc, hNt_zero]
      have hpath_cont : ContinuousAt path 0 := by
        have hlinA : ContinuousAt (fun t : ℝ => A + t • B) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        have hlinB : ContinuousAt (fun t : ℝ => B + t • A) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        exact (hsc_cont.smul hlinA).prodMk (hsc_cont.smul hlinB)
      have hphi_within :=
        (continuousOn_hornChannelPhi_closedHornFeasible r δ) (A, B) hAB_mem
      rw [ContinuousWithinAt, Metric.tendsto_nhds] at hphi_within
      have hev := hphi_within ε hε
      rw [eventually_nhdsWithin_iff] at hev
      have hpull : ∀ᶠ t in nhds (0 : ℝ),
          path t ∈ closedHornFeasible r δ →
            dist (hornChannelPhi (path t).1 (path t).2) (hornChannelPhi A B) < ε := by
        have hpath_tendsto : Filter.Tendsto path (nhds (0 : ℝ)) (nhds (A, B)) := by
          simpa [hpath_zero] using hpath_cont.tendsto
        simpa using hpath_tendsto.eventually hev
      obtain ⟨r0, hr0_pos, hr0_ball⟩ := Metric.eventually_nhds_iff.mp hpull
      let t : ℝ := min (r0 / (2 : ℝ)) ((1 : ℝ) / (2 : ℝ))
      have ht_pos : 0 < t := lt_min (half_pos hr0_pos) (by norm_num)
      have ht_dist : dist t 0 < r0 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0_pos)
      obtain ⟨_, hpair_path, hgam_lt⟩ :=
        coherenceBoost_open_feasible hAB_mem.1 ht_pos hγ_gt_neg_one hγ_lt_one
      have hgam_path : 1 - (2 : ℝ) * δ < hornChannelGamma (path t).1 (path t).2 := by
        rw [← hγ_eq]
        exact hgam_lt
      have hclosed_path : path t ∈ closedHornFeasible r δ :=
        ⟨hpair_path, le_of_lt hgam_path⟩
      have hdist_phi := hr0_ball ht_dist hclosed_path
      rw [Real.dist_eq] at hdist_phi
      have hphi_lt : hornChannelPhi (path t).1 (path t).2 < hornChannelPhi A B + ε :=
        by linarith [(abs_lt.mp hdist_phi).2]
      have hexp_le : hornChannelExponent r δ ≤ hornChannelPhi (path t).1 (path t).2 := by
        unfold hornChannelExponent
        exact csInf_le hbdd ⟨(path t).1, (path t).2, hpair_path, hgam_path, rfl⟩
      exact lt_of_le_of_lt hexp_le hphi_lt
  have heq : hornChannelPhi A B = hornChannelExponent r δ := le_antisymm hle_inf hinf_le
  refine ⟨A, B, hAB_mem, heq, ?_⟩
  intro A' B' hmem
  rw [← heq]
  exact hmin_closed A' B' hmem

theorem hornChannelExponent_le_of_closed_feasible {r : ℕ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ))
    {A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hmem : (A, B) ∈ closedHornFeasible r δ) :
    hornChannelExponent r δ ≤ hornChannelPhi A B := by
  obtain ⟨_, _, _, _, hmin⟩ := exists_hornChannel_global_minimizer r hδ_pos hδ_lt
  exact hmin A B hmem

theorem hornChannelExponent_le_of_open_feasible {r : ℕ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ))
    {A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hpair : IsHornChannelSqrtPair A B) (hgam : 1 - (2 : ℝ) * δ < hornChannelGamma A B) :
    hornChannelExponent r δ ≤ hornChannelPhi A B :=
  hornChannelExponent_le_of_closed_feasible hδ_pos hδ_lt ⟨hpair, le_of_lt hgam⟩

theorem posSemidef_reindex {IdxA IdxB : Type} [Fintype IdxA] [Fintype IdxB]
    (e : IdxA ≃ IdxB) {M : Matrix IdxA IdxA ℝ} (hM : M.PosSemidef) :
    (Matrix.reindex e e M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have hMt : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM.1
    simpa [Matrix.IsHermitian, Matrix.reindex_apply] using
      congrFun (congrFun hMt (e.symm i)) (e.symm j)
  · have h := hM.2 (fun i => x (e i))
    convert h using 1
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.reindex_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    rw [← Equiv.sum_comp e]
    simp

theorem posSemidef_fromBlocks_zero {IdxA IdxB : Type} [Fintype IdxA] [Fintype IdxB]
    {M : Matrix IdxA IdxA ℝ} (hM : M.PosSemidef) :
    (Matrix.fromBlocks M (0 : Matrix IdxA IdxB ℝ) (0 : Matrix IdxB IdxA ℝ)
      (0 : Matrix IdxB IdxB ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose]
    have hMt : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM.1
    simp [hMt]
  · have h := hM.2 (fun i => x (Sum.inl i))
    convert h using 1
    simp [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]

theorem hornChannelExponent_le_succ (r : ℕ) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ)) :
    hornChannelExponent (r + 1) δ ≤ hornChannelExponent r δ := by
  obtain ⟨A, B, ⟨⟨hA, hB, htr⟩, hgam⟩, hphi, _⟩ :=
    exists_hornChannel_global_minimizer r hδ_pos hδ_lt
  let e : Fin (r + 1) ⊕ Fin 1 ≃ Fin (r + 2) := finSumFinEquiv
  let z01 : Matrix (Fin (r + 1)) (Fin 1) ℝ := 0
  let z10 : Matrix (Fin 1) (Fin (r + 1)) ℝ := 0
  let z11 : Matrix (Fin 1) (Fin 1) ℝ := 0
  let A' : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
    Matrix.reindex e e (Matrix.fromBlocks A z01 z10 z11)
  let B' : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
    Matrix.reindex e e (Matrix.fromBlocks B z01 z10 z11)
  have hmul : ∀ X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      Matrix.reindex e e (Matrix.fromBlocks X z01 z10 z11) *
        Matrix.reindex e e (Matrix.fromBlocks Y z01 z10 z11) =
        Matrix.reindex e e (Matrix.fromBlocks (X * Y) z01 z10 z11) := by
    intro X Y
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, ← Equiv.sum_comp e]
    rcases h1 : e.symm i with a | a <;> rcases h2 : e.symm j with b | b <;>
      simp [h1, h2, z01, z10, z11, Fintype.sum_sum_type, Matrix.mul_apply]
  have htr_re : ∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      Matrix.trace (Matrix.reindex e e (Matrix.fromBlocks X z01 z10 z11)) =
        Matrix.trace X := by
    intro X
    simp [Matrix.trace, ← Equiv.sum_comp e, Fintype.sum_sum_type, z11]
  have hadd_re : ∀ X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      Matrix.reindex e e (Matrix.fromBlocks X z01 z10 z11) +
        Matrix.reindex e e (Matrix.fromBlocks Y z01 z10 z11) =
        Matrix.reindex e e (Matrix.fromBlocks (X + Y) z01 z10 z11) := by
    intro X Y; ext i j
    rcases h1 : e.symm i with a | a <;> rcases h2 : e.symm j with b | b <;>
      simp [h1, h2, z01, z10, z11]
  have hAsq' : A' * A' = Matrix.reindex e e (Matrix.fromBlocks (A * A) z01 z10 z11) :=
    hmul A A
  have hBsq' : B' * B' = Matrix.reindex e e (Matrix.fromBlocks (B * B) z01 z10 z11) :=
    hmul B B
  have hAB' : A' * B' = Matrix.reindex e e (Matrix.fromBlocks (A * B) z01 z10 z11) :=
    hmul A B
  have hpair' : IsHornChannelSqrtPair A' B' := by
    refine ⟨posSemidef_reindex e (posSemidef_fromBlocks_zero hA),
      posSemidef_reindex e (posSemidef_fromBlocks_zero hB), ?_⟩
    rw [hAsq', hBsq', hadd_re, htr_re, htr]
  have hgam' : 1 - (2 : ℝ) * δ ≤ hornChannelGamma A' B' := by
    unfold hornChannelGamma at hgam ⊢
    rw [hAB', htr_re]
    exact hgam
  have hS_re : ∀ {X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hX : X.IsHermitian),
      vonNeumannEntropy
        (Matrix.reindex e e (Matrix.fromBlocks X z01 z10 z11)) =
        vonNeumannEntropy X := by
    intro X hX
    have hZ : z11.IsHermitian := by ext i j; simp [z11]
    have hBlk : (Matrix.fromBlocks X z01 z10 z11).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose]
      have hXt : Xᵀ = X := by simpa [Matrix.IsHermitian] using hX
      simp [hXt, z01, z10, z11]
    rw [vonNeumannEntropy_reindex e hBlk, vonNeumannEntropy_fromBlocks_zero hX hZ,
      vonNeumannEntropy_zero, add_zero]
  have hphi' : hornChannelPhi A' B' = hornChannelPhi A B := by
    unfold hornChannelPhi
    rw [hAsq', hBsq', hadd_re,
      hS_re (posSemidef_sq_of_isHermitian hA.isHermitian).isHermitian,
      hS_re (posSemidef_sq_of_isHermitian hB.isHermitian).isHermitian,
      hS_re ((posSemidef_sq_of_isHermitian hA.isHermitian).add
        (posSemidef_sq_of_isHermitian hB.isHermitian)).isHermitian]
  rw [← hphi, ← hphi']
  exact hornChannelExponent_le_of_closed_feasible hδ_pos hδ_lt ⟨hpair', hgam'⟩

/-- Base level `r = 0` (`1 × 1` commuting scalars) coincides with the first MRRW bound `M₁(δ)`. -/
theorem hornChannelExponent_zero_eq_firstMrrwRate {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ)) :
    hornChannelExponent 0 δ = firstMrrwRate δ := by
  apply le_antisymm
  · set q := firstMrrwArg δ
    have hprod_nn : 0 ≤ δ * (1 - δ) := mul_nonneg (le_of_lt hδ_pos) (by linarith)
    have hprod_le : δ * (1 - δ) ≤ ((1 : ℝ) / (2 : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((1 : ℝ) / (2 : ℝ) - δ)]
    have hsqrt_le_half : Real.sqrt (δ * (1 - δ)) ≤ (1 : ℝ) / (2 : ℝ) := by
      have hs := Real.sqrt_le_sqrt hprod_le
      rwa [Real.sqrt_sq (by norm_num)] at hs
    have hq_nn : 0 ≤ q := by dsimp [q, firstMrrwArg]; linarith
    have hq_le : q ≤ 1 := by
      dsimp [q, firstMrrwArg]
      have := Real.sqrt_nonneg (δ * (1 - δ))
      linarith
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => Real.sqrt (1 - q))
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => Real.sqrt q)
    have hA_psd : A.PosSemidef :=
      Matrix.PosSemidef.diagonal (fun _ => Real.sqrt_nonneg _)
    have hB_psd : B.PosSemidef :=
      Matrix.PosSemidef.diagonal (fun _ => Real.sqrt_nonneg _)
    have hAsq : A * A = Matrix.diagonal (fun _ : Fin 1 => 1 - q) := by
      dsimp [A]; rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext _; exact Real.mul_self_sqrt (by linarith)
    have hBsq : B * B = Matrix.diagonal (fun _ : Fin 1 => q) := by
      dsimp [B]; rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext _; exact Real.mul_self_sqrt hq_nn
    have hGsq : A * A + B * B = Matrix.diagonal (fun _ : Fin 1 => (1 : ℝ)) := by
      rw [hAsq, hBsq]; ext i j; by_cases h : i = j <;> simp [h]
    have hpair : IsHornChannelSqrtPair A B := by
      refine ⟨hA_psd, hB_psd, ?_⟩
      rw [hGsq, Matrix.trace_diagonal]; simp
    have hgam : 1 - (2 : ℝ) * δ ≤ hornChannelGamma A B := by
      unfold hornChannelGamma
      dsimp [A, B]
      rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [← Real.sqrt_mul (by linarith)]
      have hprod : (1 - q) * q = ((1 - (2 : ℝ) * δ) / (2 : ℝ)) ^ 2 := by
        dsimp [q, firstMrrwArg]
        have hsq := Real.sq_sqrt hprod_nn
        nlinarith
      rw [hprod, Real.sqrt_sq (by linarith)]
      linarith
    have hphi : hornChannelPhi A B = firstMrrwRate δ := by
      unfold hornChannelPhi firstMrrwRate
      rw [hGsq, hAsq, hBsq, vonNeumannEntropy_diagonal, vonNeumannEntropy_diagonal,
        vonNeumannEntropy_diagonal]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        shannonTerm_one, sub_zero]
      rw [add_comm, shannonTerm_add_complement]
    rw [← hphi]
    exact hornChannelExponent_le_of_closed_feasible hδ_pos hδ_lt ⟨hpair, hgam⟩
  · obtain ⟨A, B, ⟨⟨hA, hB, htr⟩, hgam⟩, hphi, _⟩ :=
      exists_hornChannel_global_minimizer 0 hδ_pos hδ_lt
    rw [← hphi]
    have hA0_nn : 0 ≤ A 0 0 := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun _ => (1 : ℝ))
      simpa [dotProduct, Matrix.mulVec] using h
    have hB0_nn : 0 ≤ B 0 0 := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (fun _ => (1 : ℝ))
      simpa [dotProduct, Matrix.mulVec] using h
    have hA_diag : A = Matrix.diagonal (fun _ : Fin 1 => A 0 0) := by
      ext i j; fin_cases i; fin_cases j; rfl
    have hB_diag : B = Matrix.diagonal (fun _ : Fin 1 => B 0 0) := by
      ext i j; fin_cases i; fin_cases j; rfl
    let a : Fin 1 → ℝ := fun _ => (A 0 0) ^ 2
    let b : Fin 1 → ℝ := fun _ => (B 0 0) ^ 2
    have hAsq : A * A = Matrix.diagonal a := by
      conv_lhs => rw [hA_diag]
      rw [Matrix.diagonal_mul_diagonal]; simp [a, sq]
    have hBsq : B * B = Matrix.diagonal b := by
      conv_lhs => rw [hB_diag]
      rw [Matrix.diagonal_mul_diagonal]; simp [b, sq]
    have hGsq : A * A + B * B = Matrix.diagonal (fun _ : Fin 1 => (1 : ℝ)) := by
      have hsum : a 0 + b 0 = 1 := by
        rw [hAsq, hBsq] at htr
        simpa [Matrix.trace_diagonal] using htr
      rw [hAsq, hBsq]
      ext i j; fin_cases i; fin_cases j; simpa using hsum
    have htr_ab : (∑ i : Fin 1, (a i + b i)) = 1 := by
      rw [hAsq, hBsq] at htr
      simpa [Matrix.trace_diagonal] using htr
    have hgam_ab : 1 - (2 : ℝ) * δ ≤ (2 : ℝ) * (∑ i : Fin 1, Real.sqrt (a i * b i)) := by
      have hAB : Matrix.trace (A * B) = A 0 0 * B 0 0 := by
        conv_lhs => rw [hA_diag, hB_diag]
        simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      have hsqrt_ab : Real.sqrt (a 0 * b 0) = A 0 0 * B 0 0 := by
        dsimp [a, b]
        have hp : (A 0 0) ^ 2 * (B 0 0) ^ 2 = (A 0 0 * B 0 0) ^ 2 := by ring
        rw [hp, Real.sqrt_sq (mul_nonneg hA0_nn hB0_nn)]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hsqrt_ab]
      unfold hornChannelGamma at hgam
      rwa [hAB] at hgam
    have hbar := commuting_hornChannel_ge_firstMrrwRate a b
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) htr_ab hδ_pos hδ_lt hgam_ab
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hbar htr_ab
    rw [htr_ab] at hbar
    simp only [one_ne_zero, ↓reduceIte, one_mul, div_one] at hbar
    have hphi_eq : hornChannelPhi A B = binaryEntropy (b 0) := by
      unfold hornChannelPhi
      have hG1 : vonNeumannEntropy (A * A + B * B) = 0 := by
        rw [hGsq, vonNeumannEntropy_diagonal, Fin.sum_univ_one, shannonTerm_one]
      have hA1 : vonNeumannEntropy (A * A) = shannonTerm (a 0) := by
        rw [hAsq, vonNeumannEntropy_diagonal, Fin.sum_univ_one]
      have hB1 : vonNeumannEntropy (B * B) = shannonTerm (b 0) := by
        rw [hBsq, vonNeumannEntropy_diagonal, Fin.sum_univ_one]
      rw [hG1, hA1, hB1, sub_zero]
      have ha_eq : a 0 = 1 - b 0 := by linarith
      rw [ha_eq, add_comm, shannonTerm_add_complement]
    rwa [hphi_eq]

end TruthMines.BinaryCodeRateBounds
