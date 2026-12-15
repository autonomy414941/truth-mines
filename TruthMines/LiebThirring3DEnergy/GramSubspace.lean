import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TruthMines.LiebThirring3DEnergy.Duality

/-!
# Basis-Free Gram-Matrix Subspace Reduction for the 3D Lieb–Thirring Energy Conjecture

This module establishes the square-root-free Gram-matrix subspace reduction for the 3D
Lieb–Thirring conjecture ($\gamma = 1$):

Given any finite trial family $f_1, \dots, f_N \in C_c^\infty(\mathbb{R}^3)$ (not required to be
orthogonal) with $L^2(\mathbb{R}^3)$ Gram matrix
$$G_{jk} = \int_{\mathbb{R}^3} f_j(x) f_k(x)\,dx$$
and Dirichlet stiffness matrix
$$K_{jk} = \int_{\mathbb{R}^3} \langle \nabla f_j(x), \nabla f_k(x) \rangle\,dx,$$
together with an inverse matrix $M \in \mathbb{R}^{N \times N}$ satisfying $G M = I_N$:

* `gramMatrix3_posDef_of_mul_eq_one` and `exists_orthogonalizer_of_posDef_inv`: $G$ is strictly
  positive definite, and spectral diagonalization produces an orthogonalizer $C \in \mathbb{R}^{N \times N}$
  satisfying $C G C^T = I_N$ and $C^T C = M$;
* `gramSubspace_realizes_orthonormalFamily3`: the transformed functions
  $\psi_a(x) = \sum_{j=1}^N C_{aj} f_j(x)$ form an $L^2(\mathbb{R}^3)$-orthonormal family in
  $C_c^\infty(\mathbb{R}^3)$ whose one-body density and total kinetic energy depend **exclusively on
  the rational/algebraic inverse $M = G^{-1}$** with no square roots or eigenvalue solvers:
  $$\rho_\psi(x) = \sum_{j,k=1}^N M_{jk} f_j(x) f_k(x), \qquad
    T(\psi) = \sum_{j,k=1}^N M_{jk} K_{jk};$$
* `kineticBound3_iff_gramSubspaceBound3` and `liebThirringConjecture3D_iff_gramSubspaceBound3`:
  exact equivalence between the 3D Lieb–Thirring conjecture and the basis-free Gram-subspace
  inequality over arbitrary non-orthogonal smooth compactly supported trial families;
* `disprove_liebThirringConjecture3D_of_gramSubspace_violation`: any non-orthogonal trial family
  and exact inverse $M = G^{-1}$ violating the Gram-subspace inequality immediately refutes
  `LiebThirringConjecture3D` and yields an explicit counterexample potential $V \in C_c^\infty(\mathbb{R}^3)$.
-/

set_option autoImplicit false

open scoped Topology BigOperators Matrix
open Filter MeasureTheory Set
open TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.LiebThirring3DEnergy

noncomputable section

/-- $L^2(\mathbb{R}^3)$ Gram matrix $G_{jk} = \int_{\mathbb{R}^3} f_j(x) f_k(x)\,dx$ of a finite
trial family $f : \operatorname{Fin} N \to \mathbb{R}^3 \to \mathbb{R}$. -/
def gramMatrix3 {N : ℕ} (f : Fin N → Space3 → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k => ∫ x : Space3, f j x * f k x

/-- Dirichlet stiffness matrix $K_{jk} = \int_{\mathbb{R}^3} \langle \nabla f_j(x), \nabla f_k(x) \rangle\,dx$
of a finite trial family $f : \operatorname{Fin} N \to \mathbb{R}^3 \to \mathbb{R}$. -/
def stiffnessMatrix3 {N : ℕ} (f : Fin N → Space3 → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k => ∫ x : Space3, euclidDot3 (spaceGrad (f j) x) (spaceGrad (f k) x)

/-- Basis-free subspace projection density $\rho_M(x) = \sum_{j,k=1}^N M_{jk} f_j(x) f_k(x)$. -/
def gramSubspaceDensity3 {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → Space3 → ℝ) (x : Space3) : ℝ :=
  ∑ j : Fin N, ∑ k : Fin N, M j k * f j x * f k x

/-- Basis-free subspace kinetic energy $\operatorname{Tr}(M^T K) = \sum_{j,k=1}^N M_{jk} K_{jk}$. -/
def gramSubspaceKinetic3 {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → Space3 → ℝ) : ℝ :=
  ∑ j : Fin N, ∑ k : Fin N, M j k * stiffnessMatrix3 f j k

lemma gramMatrix3_transpose {N : ℕ} (f : Fin N → Space3 → ℝ) :
    (gramMatrix3 f)ᵀ = gramMatrix3 f := by
  ext j k
  change (∫ x : Space3, f k x * f j x) = ∫ x : Space3, f j x * f k x
  exact integral_congr_ae (ae_of_all _ (fun x => mul_comm (f k x) (f j x)))

lemma gramMatrix3_isHermitian {N : ℕ} (f : Fin N → Space3 → ℝ) :
    (gramMatrix3 f).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact gramMatrix3_transpose f

lemma quadratic_gramMatrix3_eq_integral_sq {N : ℕ} {f : Fin N → Space3 → ℝ}
    (hf : ∀ j : Fin N, IsSmoothCompact3 (f j)) (v : Fin N → ℝ) :
    dotProduct v ((gramMatrix3 f).mulVec v) =
      ∫ x : Space3, (∑ j : Fin N, v j * f j x) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, gramMatrix3]
  have hint_jk (j k : Fin N) : Integrable (fun x : Space3 => (v j * v k) * (f j x * f k x)) :=
    (((hf j).mul (hf k)).smul (v j * v k)).isTestFunction3_univ.integrable
  have hrow (j : Fin N) :
      v j * (∑ k : Fin N, (∫ x : Space3, f j x * f k x) * v k) =
        ∫ x : Space3, ∑ k : Fin N, (v j * v k) * (f j x * f k x) := by
    rw [Finset.mul_sum]
    have hterm (k : Fin N) :
        v j * ((∫ x : Space3, f j x * f k x) * v k) =
          ∫ x : Space3, (v j * v k) * (f j x * f k x) := by
      rw [integral_const_mul]
      ring
    simp_rw [hterm]
    rw [← integral_finsetSum Finset.univ (fun k _ => hint_jk j k)]
  simp_rw [hrow]
  have hint_row (j : Fin N) :
      Integrable (fun x : Space3 => ∑ k : Fin N, (v j * v k) * (f j x * f k x)) :=
    integrable_finsetSum Finset.univ (fun k _ => hint_jk j k)
  rw [← integral_finsetSum Finset.univ (fun j _ => hint_row j)]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  dsimp only
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- The $L^2(\mathbb{R}^3)$ Gram matrix of any smooth compactly supported trial family is positive
semidefinite. -/
theorem gramMatrix3_posSemidef {N : ℕ} {f : Fin N → Space3 → ℝ}
    (hf : ∀ j : Fin N, IsSmoothCompact3 (f j)) :
    (gramMatrix3 f).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨gramMatrix3_isHermitian f, fun v => ?_⟩
  have hstar : star v = v := rfl
  rw [hstar, quadratic_gramMatrix3_eq_integral_sq hf v]
  exact integral_nonneg (fun _ => sq_nonneg _)

/-- Whenever `gramMatrix3 f * M = 1`, the Gram matrix `gramMatrix3 f` is strictly positive definite. -/
theorem gramMatrix3_posDef_of_mul_eq_one {N : ℕ} {f : Fin N → Space3 → ℝ}
    (hf : ∀ j : Fin N, IsSmoothCompact3 (f j))
    {M : Matrix (Fin N) (Fin N) ℝ} (hGM : gramMatrix3 f * M = 1) :
    (gramMatrix3 f).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨gramMatrix3_isHermitian f, fun v hv => ?_⟩
  have hstar : star v = v := rfl
  rw [hstar]
  have hnn : 0 ≤ dotProduct v ((gramMatrix3 f).mulVec v) := by
    rw [quadratic_gramMatrix3_eq_integral_sq hf v]
    exact integral_nonneg (fun _ => sq_nonneg _)
  refine lt_of_le_of_ne hnn (fun hzero => hv ?_)
  have hint0 : (∫ x : Space3, (∑ j : Fin N, v j * f j x) ^ 2) = 0 := by
    rw [← quadratic_gramMatrix3_eq_integral_sq hf v]
    exact hzero.symm
  let g : Space3 → ℝ := fun x => ∑ j : Fin N, v j * f j x
  have hg_sc : IsSmoothCompact3 g :=
    IsSmoothCompact3.sum Finset.univ (fun j _ => (hf j).smul (v j))
  have hGv : (gramMatrix3 f).mulVec v = 0 := by
    ext k
    simp only [Pi.zero_apply]
    have hmul_k : ((gramMatrix3 f).mulVec v) k = ∫ x : Space3, f k x * g x := by
      unfold Matrix.mulVec dotProduct gramMatrix3 g
      have hterm (j : Fin N) :
          (∫ x : Space3, f k x * f j x) * v j = ∫ x : Space3, f k x * (v j * f j x) := by
        have : (fun x : Space3 => f k x * (v j * f j x)) = fun x => v j * (f k x * f j x) := by
          ext x; ring
        rw [this, integral_const_mul]; ring
      simp_rw [hterm]
      have hint_kj (j : Fin N) : Integrable (fun x : Space3 => f k x * (v j * f j x)) :=
        ((hf k).mul ((hf j).smul (v j))).isTestFunction3_univ.integrable
      rw [← integral_finsetSum Finset.univ (fun j _ => hint_kj j)]
      refine integral_congr_ae (ae_of_all _ (fun x => ?_))
      dsimp only
      rw [Finset.mul_sum]
    have hcs := sq_integral3_mul_le
      (hf k).continuous.aestronglyMeasurable
      hg_sc.continuous.aestronglyMeasurable
      (hf k).integrable_sq
      hg_sc.integrable_sq
    rw [← hmul_k] at hcs
    have hg0 : (∫ x : Space3, (g x) ^ 2) = 0 := hint0
    rw [hg0, mul_zero] at hcs
    nlinarith [sq_nonneg (((gramMatrix3 f).mulVec v) k)]
  have hMG : M * gramMatrix3 f = 1 := mul_eq_one_comm.mp hGM
  calc
    v = (1 : Matrix (Fin N) (Fin N) ℝ).mulVec v := (Matrix.one_mulVec v).symm
    _ = (M * gramMatrix3 f).mulVec v := by rw [hMG]
    _ = M.mulVec ((gramMatrix3 f).mulVec v) := (Matrix.mulVec_mulVec v M (gramMatrix3 f)).symm
    _ = M.mulVec 0 := by rw [hGv]
    _ = 0 := Matrix.mulVec_zero M

/-- Spectral Cholesky/whitening factorization: for any positive definite real matrix $G$ and inverse
$M$ satisfying $G M = I_N$, there exists $C \in \mathbb{R}^{N \times N}$ such that
$C G C^T = I_N$ and $C^T C = M$. -/
theorem exists_orthogonalizer_of_posDef_inv {N : ℕ}
    {G M : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef) (hGM : G * M = 1) :
    ∃ C : Matrix (Fin N) (Fin N) ℝ, C * G * Cᵀ = 1 ∧ Cᵀ * C = M := by
  have hH : G.IsHermitian := hG.isHermitian
  let Uu := hH.eigenvectorUnitary
  let U : Matrix (Fin N) (Fin N) ℝ := (Uu : Matrix (Fin N) (Fin N) ℝ)
  have hstarU : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := by
    rw [← hstarU]
    exact Unitary.coe_star_mul_self Uu
  have hdiag : Uᵀ * G * U = Matrix.diagonal hH.eigenvalues := by
    have hconj := hH.conjStarAlgAut_star_eigenvectorUnitary
    have h1 :
        Unitary.conjStarAlgAut ℝ (Matrix (Fin N) (Fin N) ℝ) (star Uu) G = Uᵀ * G * U := by
      rw [Unitary.conjStarAlgAut_star_apply]
      change star U * G * U = Uᵀ * G * U
      rw [hstarU]
    have h2 :
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = Matrix.diagonal hH.eigenvalues := rfl
    rwa [h1, h2] at hconj
  let d : Fin N → ℝ := fun i => (Real.sqrt (hH.eigenvalues i))⁻¹
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal d
  let C : Matrix (Fin N) (Fin N) ℝ := D * Uᵀ
  have hDt : Dᵀ = D := Matrix.diagonal_transpose d
  have hCt : Cᵀ = U * D := by
    dsimp [C]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hDt]
  have hCGCt : C * G * Cᵀ = 1 := by
    rw [hCt]
    dsimp [C]
    have hassoc : D * Uᵀ * G * (U * D) = D * (Uᵀ * G * U) * D := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hdiag]
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hdiag_one : (fun i : Fin N => d i * hH.eigenvalues i * d i) = fun _ => (1 : ℝ) := by
      ext i
      dsimp [d]
      have hpos : 0 < hH.eigenvalues i := hG.eigenvalues_pos i
      have hsq : Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i :=
        Real.mul_self_sqrt hpos.le
      have hsne : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsne]
      linarith
    rw [hdiag_one, Matrix.diagonal_one]
  refine ⟨C, hCGCt, ?_⟩
  have hGCtC : G * (Cᵀ * C) = 1 := by
    have h1 : C * (G * Cᵀ) = 1 := by simpa only [Matrix.mul_assoc] using hCGCt
    have h2 : (G * Cᵀ) * C = 1 := mul_eq_one_comm.mp h1
    simpa only [Matrix.mul_assoc] using h2
  have hMG : M * G = 1 := mul_eq_one_comm.mp hGM
  calc
    Cᵀ * C = 1 * (Cᵀ * C) := (Matrix.one_mul (Cᵀ * C)).symm
    _ = (M * G) * (Cᵀ * C) := by rw [hMG]
    _ = M * (G * (Cᵀ * C)) := Matrix.mul_assoc M G (Cᵀ * C)
    _ = M * 1 := by rw [hGCtC]
    _ = M := Matrix.mul_one M

lemma spaceGrad_finset_sum_smul {N : ℕ} {f : Fin N → Space3 → ℝ}
    (hf : ∀ j : Fin N, IsSmoothCompact3 (f j)) (w : Fin N → ℝ) (x : Space3) :
    spaceGrad (fun y => ∑ j : Fin N, w j * f j y) x =
      (∑ j : Fin N, w j * (spaceGrad (f j) x).1,
       ∑ j : Fin N, w j * (spaceGrad (f j) x).2.1,
       ∑ j : Fin N, w j * (spaceGrad (f j) x).2.2) := by
  have hdiff (j : Fin N) : DifferentiableAt ℝ (f j) x :=
    ((hf j).contDiff_one.differentiable one_ne_zero) x
  have hlin_set (s : Finset (Fin N)) (v : Space3) :
      fderiv ℝ (fun y : Space3 => ∑ j ∈ s, w j * f j y) x v =
        ∑ j ∈ s, w j * fderiv ℝ (f j) x v := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hfn :
          (fun y : Space3 => ∑ j ∈ insert a s, w j * f j y) =
            (w a) • (f a) + (fun y : Space3 => ∑ j ∈ s, w j * f j y) := by
        ext y; simp [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hds : DifferentiableAt ℝ (fun y : Space3 => ∑ j ∈ s, w j * f j y) x := by
        have hfn_s : (fun y : Space3 => ∑ j ∈ s, w j * f j y) =
            ∑ j ∈ s, (fun y : Space3 => w j * f j y) := by ext y; simp
        rw [hfn_s]
        exact DifferentiableAt.sum (fun j _ => (hdiff j).const_mul (w j))
      rw [hfn, fderiv_add ((hdiff a).const_smul (w a)) hds,
        add_apply, fderiv_const_smul (hdiff a),
        smul_apply, smul_eq_mul, ih, Finset.sum_insert ha]
  have hlin (v : Space3) := hlin_set Finset.univ v
  unfold spaceGrad
  rw [hlin (1, 0, 0), hlin (0, 1, 0), hlin (0, 0, 1)]

/-- Every smooth compactly supported trial family $f$ with invertible Gram matrix $G M = I_N$ spans
an explicit $L^2(\mathbb{R}^3)$-orthonormal family $\psi$ in $C_c^\infty(\mathbb{R}^3)$ whose
density is $\rho_M(x)$ and whose kinetic energy is $\operatorname{Tr}(M^T K)$. -/
theorem gramSubspace_realizes_orthonormalFamily3 {N : ℕ} {f : Fin N → Space3 → ℝ}
    (hf : ∀ j : Fin N, IsSmoothCompact3 (f j))
    {M : Matrix (Fin N) (Fin N) ℝ} (hGM : gramMatrix3 f * M = 1) :
    ∃ ψ : Fin N → Space3 → ℝ,
      IsOrthonormalFamily3 ψ ∧
      (∀ x : Space3, familyDensity3 ψ x = gramSubspaceDensity3 M f x) ∧
      familyKinetic3 ψ = gramSubspaceKinetic3 M f := by
  have hposDef := gramMatrix3_posDef_of_mul_eq_one hf hGM
  obtain ⟨C, hCGCt, hCtC⟩ := exists_orthogonalizer_of_posDef_inv hposDef hGM
  let ψ : Fin N → Space3 → ℝ := fun a x => ∑ j : Fin N, C a j * f j x
  have hψ_sc (a : Fin N) : IsSmoothCompact3 (ψ a) :=
    IsSmoothCompact3.sum Finset.univ (fun j _ => (hf j).smul (C a j))
  have hψ_orth (a b : Fin N) :
      (∫ x : Space3, ψ a x * ψ b x) = if a = b then 1 else 0 := by
    have hexp (x : Space3) :
        ψ a x * ψ b x = ∑ j : Fin N, ∑ k : Fin N, (C a j * C b k) * (f j x * f k x) := by
      dsimp [ψ]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    simp_rw [hexp]
    have hint_jk (j k : Fin N) :
        Integrable (fun x : Space3 => (C a j * C b k) * (f j x * f k x)) :=
      (((hf j).mul (hf k)).smul (C a j * C b k)).isTestFunction3_univ.integrable
    rw [integral_finsetSum Finset.univ
      (fun j _ => integrable_finsetSum Finset.univ (fun k _ => hint_jk j k))]
    have hinner (j : Fin N) :
        (∫ x : Space3, ∑ k : Fin N, (C a j * C b k) * (f j x * f k x)) =
          ∑ k : Fin N, (C a j * C b k) * gramMatrix3 f j k := by
      rw [integral_finsetSum Finset.univ (fun k _ => hint_jk j k)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_const_mul]
      rfl
    simp_rw [hinner]
    have hmat :
        (∑ j : Fin N, ∑ k : Fin N, (C a j * C b k) * gramMatrix3 f j k) =
          (C * gramMatrix3 f * Cᵀ) a b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [hmat, hCGCt, Matrix.one_apply]
  have hcol_sum (j k : Fin N) : (∑ a : Fin N, C a j * C a k) = M j k := by
    rw [← hCtC]
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hdens (x : Space3) : familyDensity3 ψ x = gramSubspaceDensity3 M f x := by
    unfold familyDensity3 gramSubspaceDensity3
    have hsq_a (a : Fin N) :
        (ψ a x) ^ 2 = ∑ j : Fin N, ∑ k : Fin N, (C a j * C a k) * (f j x * f k x) := by
      dsimp [ψ]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    simp_rw [hsq_a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_mul, hcol_sum j k]
    ring
  have hkin : familyKinetic3 ψ = gramSubspaceKinetic3 M f := by
    unfold familyKinetic3 gramSubspaceKinetic3 stiffnessMatrix3
    have hint_grad_jk (j k : Fin N) :
        Integrable (fun x : Space3 => euclidDot3 (spaceGrad (f j) x) (spaceGrad (f k) x)) :=
      (hf j).memH1Zero3_univ.integrable_grad_dot (hf k).memH1Zero3_univ
    have hkin_a (a : Fin N) :
        (∫ x : Space3, gradNormSq3 (ψ a) x) =
          ∑ j : Fin N, ∑ k : Fin N,
            (C a j * C a k) * (∫ x : Space3, euclidDot3 (spaceGrad (f j) x) (spaceGrad (f k) x)) := by
      have hpt_a (x : Space3) :
          gradNormSq3 (ψ a) x =
            ∑ j : Fin N, ∑ k : Fin N,
              (C a j * C a k) * euclidDot3 (spaceGrad (f j) x) (spaceGrad (f k) x) := by
        unfold gradNormSq3
        dsimp [ψ]
        rw [spaceGrad_finset_sum_smul hf (C a) x]
        unfold euclidDot3
        dsimp only
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
      simp_rw [hpt_a]
      rw [integral_finsetSum Finset.univ
        (fun j _ => integrable_finsetSum Finset.univ
          (fun k _ => (hint_grad_jk j k).const_mul (C a j * C a k)))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [integral_finsetSum Finset.univ
        (fun k _ => (hint_grad_jk j k).const_mul (C a j * C a k))]
      refine Finset.sum_congr rfl (fun k _ => integral_const_mul _ _)
    simp_rw [hkin_a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_mul, hcol_sum j k]
  exact ⟨ψ, ⟨hψ_sc, hψ_orth⟩, hdens, hkin⟩

/-- The basis-free 3D Gram-matrix subspace inequality with constant $K$:
for every $N \in \mathbb{N}$, every smooth compactly supported trial family
$f : \operatorname{Fin} N \to \mathbb{R}^3 \to \mathbb{R}$, and every matrix
$M \in \mathbb{R}^{N \times N}$ satisfying $G(f) M = I_N$,
$K \int_{\mathbb{R}^3} \rho_M(x)^{5/3}\,dx \le \operatorname{Tr}(M^T K(f))$. -/
def GramSubspaceBound3 (K : ℝ) : Prop :=
  ∀ (N : ℕ) (f : Fin N → Space3 → ℝ), (∀ j : Fin N, IsSmoothCompact3 (f j)) →
    ∀ M : Matrix (Fin N) (Fin N) ℝ, gramMatrix3 f * M = 1 →
      K * (∫ x : Space3, (gramSubspaceDensity3 M f x) ^ ((5 : ℝ) / 3)) ≤
        gramSubspaceKinetic3 M f

/-- Exact equivalence between the 3D fermionic kinetic-energy bound over orthonormal families and
the square-root-free Gram-matrix subspace bound over arbitrary linearly independent trial families. -/
theorem kineticBound3_iff_gramSubspaceBound3 (K : ℝ) :
    LiebThirringKineticBound3 K ↔ GramSubspaceBound3 K := by
  refine ⟨fun hkin N f hf M hGM => ?_, fun hgram N ψ hψ => ?_⟩
  · obtain ⟨ψ, hψ, hdens, hkin_eq⟩ := gramSubspace_realizes_orthonormalFamily3 hf hGM
    have h := hkin N ψ hψ
    have hdens_eq : (fun x : Space3 => (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) =
        fun x : Space3 => (gramSubspaceDensity3 M f x) ^ ((5 : ℝ) / 3) := by
      ext x; rw [hdens x]
    rwa [hdens_eq, hkin_eq] at h
  · have hG_id : gramMatrix3 ψ * (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
      rw [Matrix.mul_one]
      ext i j
      rw [gramMatrix3, hψ.orthonormal i j, Matrix.one_apply]
    have h := hgram N ψ hψ.smoothCompact 1 hG_id
    have hdens_id (x : Space3) : gramSubspaceDensity3 1 ψ x = familyDensity3 ψ x := by
      unfold gramSubspaceDensity3 familyDensity3
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [Matrix.one_apply, sq]
    have hkin_id : gramSubspaceKinetic3 1 ψ = familyKinetic3 ψ := by
      unfold gramSubspaceKinetic3 familyKinetic3 stiffnessMatrix3 gradNormSq3
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [Matrix.one_apply]
    have hdens_eq : (fun x : Space3 => (gramSubspaceDensity3 1 ψ x) ^ ((5 : ℝ) / 3)) =
        fun x : Space3 => (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) := by
      ext x; rw [hdens_id x]
    rwa [hdens_eq, hkin_id] at h

/-- Exact equivalence between the 3D Lieb–Thirring Conjecture ($L_{1,3} = (15\pi^2)^{-1}$) and the
basis-free Gram-matrix subspace inequality at $K_3^{\mathrm{cl}} = \frac{3}{5}(6\pi^2)^{2/3}$. -/
theorem liebThirringConjecture3D_iff_gramSubspaceBound3 :
    LiebThirringConjecture3D ↔ GramSubspaceBound3 liebThirringClassicalK3 :=
  liebThirringConjecture3D_iff_kineticBound3.trans
    (kineticBound3_iff_gramSubspaceBound3 liebThirringClassicalK3)

/-- Certified counterexample bridge: any non-orthogonal trial family $f \in (C_c^\infty(\mathbb{R}^3))^N$
and inverse Gram matrix $M$ ($G(f) M = I_N$) with
$\operatorname{Tr}(M^T K(f)) < K_3^{\mathrm{cl}} \int \rho_M^{5/3}$ refutes
`LiebThirringConjecture3D` and yields an explicit violating potential $V \in C_c^\infty(\mathbb{R}^3)$. -/
theorem disprove_liebThirringConjecture3D_of_gramSubspace_violation
    {N : ℕ} {f : Fin N → Space3 → ℝ} (hf : ∀ j : Fin N, IsSmoothCompact3 (f j))
    {M : Matrix (Fin N) (Fin N) ℝ} (hGM : gramMatrix3 f * M = 1)
    (hviol :
      gramSubspaceKinetic3 M f <
        liebThirringClassicalK3 * ∫ x : Space3, (gramSubspaceDensity3 M f x) ^ ((5 : ℝ) / 3)) :
    ¬ LiebThirringConjecture3D ∧
      ∃ (V : Space3 → ℝ) (ψ : Fin N → Space3 → ℝ),
        IsSmoothCompact3 V ∧
        IsOrthonormalFamily3 ψ ∧
        liebThirringClassicalL3 * (∫ x : Space3, (negPart (V x)) ^ ((5 : ℝ) / 2)) <
          finiteRankNegTrace3 V N ψ := by
  obtain ⟨ψ, hψ, hdens, hkin_eq⟩ := gramSubspace_realizes_orthonormalFamily3 hf hGM
  have hdens_eq :
      (∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) =
        ∫ x : Space3, (gramSubspaceDensity3 M f x) ^ ((5 : ℝ) / 3) := by
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    dsimp only; rw [hdens x]
  have hviol_ψ :
      familyKinetic3 ψ <
        liebThirringClassicalK3 * ∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) := by
    rwa [hkin_eq, hdens_eq]
  obtain ⟨V, hV_sc, hV_viol⟩ :=
    exists_smoothCompact_counterexample_of_kinetic_violation liebThirringClassicalK3_pos hψ hviol_ψ
  rw [dualSpectralConstant3_classical] at hV_viol
  refine ⟨fun hconj => absurd (hconj V hV_sc N ψ hψ) (not_le_of_gt hV_viol),
    ⟨V, ψ, hV_sc, hψ, hV_viol⟩⟩

end

end TruthMines.LiebThirring3DEnergy
