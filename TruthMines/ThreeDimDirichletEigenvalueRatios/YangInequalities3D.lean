import TruthMines.ThreeDimDirichletEigenvalueRatios.SobolevCalculus3D

/-!
# Weak 3D Dirichlet Spectra and First-Principles Proofs of 3D Yang's First Inequalities ($m = 1, 2, 3$)

This module defines the weak variational spectral structures `DirichletFirst3Spectrum3D Ω` and
`DirichletFirst4Spectrum3D Ω` on an arbitrary bounded open domain `Ω ⊂ ℝ³` from our concrete
Sobolev closure `MemH1Zero3 Ω`, derives the 1-, 2-, and 3-mode shifted Rayleigh–Ritz inequalities,
and proves **all three cases ($m = 1, 2, 3$) of Yang's first inequality in dimension $n = 3$**
entirely from first principles without boundary smoothness assumptions:

* **$m = 1$ (`thompson_second_eigenvalue_ratio_le`, Thompson 1969)**:
  $$3 \lambda_2 \le 7 \lambda_1 \quad\Longleftrightarrow\quad \frac{\lambda_2}{\lambda_1} \le \frac{7}{3}.$$
* **$m = 2$ (`yang_first_inequality_3d_m2`, Yang 1991)**:
  $$(\lambda_3 - \lambda_1)(3\lambda_3 - 7\lambda_1) + (\lambda_3 - \lambda_2)(3\lambda_3 - 7\lambda_2) \le 0,$$
  yielding $\lambda_3 / \lambda_1 < 1283 / 500 = 2.566$ whenever $\lambda_2 / \lambda_1 \le 243 / 200 = 1.215$.
* **$m = 3$ (`yang_first_inequality_3d_m3`, Yang 1991)**:
  $$\sum_{i=1}^3 (\lambda_4 - \lambda_i)(3\lambda_4 - 7\lambda_i) \le 0,$$
  together with the square-root-free quadratic elimination lemma `yang4_ratio_lt_of_quadratic_pos`
  discharging both $\lambda_4 / \lambda_1 < 323 / 100$ and
  $(\lambda_2 + \lambda_3 + \lambda_4) / \lambda_1 < 167 / 25$ on the low-$x$ and lower-trapezoid
  regions.
-/

set_option autoImplicit false

open MeasureTheory

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

noncomputable section

lemma integrable3_add_fn {f g : Space3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p => f p + g p) := hf.add hg

lemma integrable3_sub_fn {f g : Space3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p => f p - g p) := hf.sub hg

lemma integral3_add_fn {f g : Space3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ p : Space3, (f p + g p)) = (∫ p : Space3, f p) + (∫ p : Space3, g p) :=
  integral_add hf hg

lemma integral3_sub_fn {f g : Space3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ p : Space3, (f p - g p)) = (∫ p : Space3, f p) - (∫ p : Space3, g p) :=
  integral_sub hf hg

/-! ### Weak first-three 3D Dirichlet spectrum and $m = 1, 2$ Yang / Thompson inequalities -/

/-- Weak variational characterization of the first three Dirichlet Laplacian eigenvalues
`0 < lam1 ≤ lam2 ≤ lam3` and first two $L^2$-orthonormal eigenfunctions `u1, u2 ∈ H^1_0(Ω)` on a
bounded open three-dimensional domain `Ω ⊂ ℝ³`, with `u1 ≥ 0` bounded in $L^\infty(\Omega)$. -/
structure DirichletFirst3Spectrum3D (Ω : Set Space3) where
  isOpen_domain : IsOpen Ω
  isBounded_domain : Bornology.IsBounded Ω
  lam1 : ℝ
  lam2 : ℝ
  lam3 : ℝ
  lam1_pos : 0 < lam1
  lam1_le_lam2 : lam1 ≤ lam2
  lam2_le_lam3 : lam2 ≤ lam3
  u1 : Space3 → ℝ
  du1 : Space3 → Space3
  u2 : Space3 → ℝ
  du2 : Space3 → Space3
  memH1_u1 : MemH1Zero3 Ω u1 du1
  memH1_u2 : MemH1Zero3 Ω u2 du2
  u1_nonneg : ∀ p, 0 ≤ u1 p
  u1_upper : ℝ
  u1_upper_nonneg : 0 ≤ u1_upper
  u1_le_upper : ∀ p, u1 p ≤ u1_upper
  norm_sq_u1 : ∫ p : Space3, (u1 p) ^ 2 = 1
  norm_sq_u2 : ∫ p : Space3, (u2 p) ^ 2 = 1
  orth_u1_u2 : ∫ p : Space3, u1 p * u2 p = 0
  weak_eigen_u1 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
    MemH1Zero3 Ω φ dφ →
      ∫ p : Space3, euclidDot3 (du1 p) (dφ p) = lam1 * ∫ p : Space3, u1 p * φ p
  weak_eigen_u2 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
    MemH1Zero3 Ω φ dφ →
      ∫ p : Space3, euclidDot3 (du2 p) (dφ p) = lam2 * ∫ p : Space3, u2 p * φ p
  rayleigh_lam2 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
    MemH1Zero3 Ω φ dφ →
      (∫ p : Space3, φ p * u1 p = 0) →
      lam2 * ∫ p : Space3, (φ p) ^ 2 ≤ ∫ p : Space3, euclidDot3 (dφ p) (dφ p)
  rayleigh_lam3 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
    MemH1Zero3 Ω φ dφ →
      (∫ p : Space3, φ p * u1 p = 0) →
      (∫ p : Space3, φ p * u2 p = 0) →
      lam3 * ∫ p : Space3, (φ p) ^ 2 ≤ ∫ p : Space3, euclidDot3 (dφ p) (dφ p)

namespace DirichletFirst3Spectrum3D

variable {Ω : Set Space3} (S : DirichletFirst3Spectrum3D Ω)

/-- Negating `(u2, du2) ↦ (-u2, -du2)` preserves `DirichletFirst3Spectrum3D Ω`. -/
def negSecond (S : DirichletFirst3Spectrum3D Ω) : DirichletFirst3Spectrum3D Ω where
  isOpen_domain := S.isOpen_domain
  isBounded_domain := S.isBounded_domain
  lam1 := S.lam1
  lam2 := S.lam2
  lam3 := S.lam3
  lam1_pos := S.lam1_pos
  lam1_le_lam2 := S.lam1_le_lam2
  lam2_le_lam3 := S.lam2_le_lam3
  u1 := S.u1
  du1 := S.du1
  u2 := fun p => -S.u2 p
  du2 := fun p => neg3 (S.du2 p)
  memH1_u1 := S.memH1_u1
  memH1_u2 := S.memH1_u2.neg
  u1_nonneg := S.u1_nonneg
  u1_upper := S.u1_upper
  u1_upper_nonneg := S.u1_upper_nonneg
  u1_le_upper := S.u1_le_upper
  norm_sq_u1 := S.norm_sq_u1
  norm_sq_u2 := by simpa using S.norm_sq_u2
  orth_u1_u2 := by
    have heq : (fun p : Space3 => S.u1 p * (-S.u2 p)) = fun p => -(S.u1 p * S.u2 p) := by
      ext p; ring
    rw [heq, integral_neg, S.orth_u1_u2, neg_zero]
  weak_eigen_u1 := S.weak_eigen_u1
  weak_eigen_u2 := fun φ dφ hφ => by
    have heq1 : (fun p : Space3 => euclidDot3 (neg3 (S.du2 p)) (dφ p)) =
        fun p => -euclidDot3 (S.du2 p) (dφ p) := by
      ext p; unfold euclidDot3 neg3; ring
    have heq2 : (fun p : Space3 => (-S.u2 p) * φ p) = fun p => -(S.u2 p * φ p) := by
      ext p; ring
    rw [heq1, heq2, integral_neg, integral_neg, S.weak_eigen_u2 φ dφ hφ]; ring
  rayleigh_lam2 := S.rayleigh_lam2
  rayleigh_lam3 := fun φ dφ hφ h1 h2 => by
    refine S.rayleigh_lam3 φ dφ hφ h1 ?_
    have heq : (fun p : Space3 => φ p * (-S.u2 p)) = fun p => -(φ p * S.u2 p) := by ext p; ring
    rw [heq, integral_neg] at h2; linarith

lemma energy_u1 : ∫ p : Space3, euclidDot3 (S.du1 p) (S.du1 p) = S.lam1 := by
  have h := S.weak_eigen_u1 S.u1 S.du1 S.memH1_u1
  have hsq : (fun p : Space3 => S.u1 p * S.u1 p) = fun p => (S.u1 p) ^ 2 := by ext p; ring
  rw [hsq, S.norm_sq_u1, mul_one] at h; exact h

lemma energy_u2 : ∫ p : Space3, euclidDot3 (S.du2 p) (S.du2 p) = S.lam2 := by
  have h := S.weak_eigen_u2 S.u2 S.du2 S.memH1_u2
  have hsq : (fun p : Space3 => S.u2 p * S.u2 p) = fun p => (S.u2 p) ^ 2 := by ext p; ring
  rw [hsq, S.norm_sq_u2, mul_one] at h; exact h

lemma energy_orth_u1_u2 : ∫ p : Space3, euclidDot3 (S.du1 p) (S.du2 p) = 0 := by
  rw [S.weak_eigen_u1 S.u2 S.du2 S.memH1_u2, S.orth_u1_u2, mul_zero]

/-- 1-mode shifted Rayleigh–Ritz inequality (`τ ≤ lam2`):
`0 ≤ ∫ |∇φ|² - τ ∫ φ² + (τ - lam1) ⟨φ, u1⟩²`. -/
theorem rayleigh_lam2_general {φ : Space3 → ℝ} {dφ : Space3 → Space3}
    (hφ : MemH1Zero3 Ω φ dφ) {τ : ℝ} (hτ : τ ≤ S.lam2) :
    0 ≤ (∫ p : Space3, euclidDot3 (dφ p) (dφ p)) - τ * (∫ p : Space3, (φ p) ^ 2) +
      (τ - S.lam1) * (∫ p : Space3, φ p * S.u1 p) ^ 2 := by
  set a₁ : ℝ := ∫ p : Space3, φ p * S.u1 p
  let ψ : Space3 → ℝ := fun p => φ p - a₁ * S.u1 p
  let dψ : Space3 → Space3 := fun p => sub3 (dφ p) (smul3 a₁ (S.du1 p))
  have hψ : MemH1Zero3 Ω ψ dψ := hφ.sub (S.memH1_u1.smul a₁)
  have hi_φ1 := hφ.integrable_mul S.memH1_u1
  have hψ1 : ∫ p : Space3, ψ p * S.u1 p = 0 := by
    have heq : (fun p : Space3 => ψ p * S.u1 p) =
        fun p => φ p * S.u1 p - a₁ * (S.u1 p) ^ 2 := by ext p; dsimp only [ψ]; ring
    rw [heq, integral3_sub_fn hi_φ1 (S.memH1_u1.integrable_sq.const_mul a₁),
      integral_const_mul, S.norm_sq_u1]
    dsimp only [a₁]; ring
  have hrr := (mul_le_mul_of_nonneg_right hτ (integral_nonneg (fun _ => sq_nonneg _))).trans
    (S.rayleigh_lam2 ψ dψ hψ hψ1)
  have hnorm : ∫ p : Space3, (ψ p) ^ 2 = (∫ p : Space3, (φ p) ^ 2) - a₁ ^ 2 := by
    have heq : (fun p : Space3 => (ψ p) ^ 2) =
        fun p => ((φ p) ^ 2 + a₁ ^ 2 * (S.u1 p) ^ 2) - (2 * a₁) * (φ p * S.u1 p) := by
      ext p; dsimp only [ψ]; ring
    rw [heq,
      integral3_sub_fn (integrable3_add_fn hφ.integrable_sq (S.memH1_u1.integrable_sq.const_mul (a₁ ^ 2)))
        (hi_φ1.const_mul (2 * a₁)),
      integral3_add_fn hφ.integrable_sq (S.memH1_u1.integrable_sq.const_mul (a₁ ^ 2)),
      integral_const_mul, integral_const_mul, S.norm_sq_u1]
    dsimp only [a₁]; ring
  have hg1 : ∫ p : Space3, euclidDot3 (S.du1 p) (dφ p) = S.lam1 * a₁ := by
    rw [S.weak_eigen_u1 φ dφ hφ]
    have heq : (fun p : Space3 => S.u1 p * φ p) = fun p => φ p * S.u1 p := by ext p; ring
    rw [heq]
  have henergy :
      ∫ p : Space3, euclidDot3 (dψ p) (dψ p) =
        (∫ p : Space3, euclidDot3 (dφ p) (dφ p)) - S.lam1 * a₁ ^ 2 := by
    have heq : (fun p : Space3 => euclidDot3 (dψ p) (dψ p)) =
        fun p => (euclidDot3 (dφ p) (dφ p) + a₁ ^ 2 * euclidDot3 (S.du1 p) (S.du1 p)) -
          (2 * a₁) * euclidDot3 (S.du1 p) (dφ p) := by
      ext p; dsimp only [dψ, sub3, smul3, euclidDot3]; ring
    have hi0 := hφ.integrable_grad_dot hφ
    have hi1 := S.memH1_u1.integrable_grad_dot S.memH1_u1
    have hi10 := S.memH1_u1.integrable_grad_dot hφ
    rw [heq,
      integral3_sub_fn (integrable3_add_fn hi0 (hi1.const_mul (a₁ ^ 2))) (hi10.const_mul (2 * a₁)),
      integral3_add_fn hi0 (hi1.const_mul (a₁ ^ 2)),
      integral_const_mul, integral_const_mul, S.energy_u1, hg1]
    ring
  rw [hnorm, henergy] at hrr
  linarith

/-- 2-mode shifted Rayleigh–Ritz inequality (`τ ≤ lam3`):
`0 ≤ ∫ |∇φ|² - τ ∫ φ² + (τ - lam1) ⟨φ, u1⟩² + (τ - lam2) ⟨φ, u2⟩²`. -/
theorem rayleigh_lam3_general {φ : Space3 → ℝ} {dφ : Space3 → Space3}
    (hφ : MemH1Zero3 Ω φ dφ) {τ : ℝ} (hτ : τ ≤ S.lam3) :
    0 ≤ (∫ p : Space3, euclidDot3 (dφ p) (dφ p)) - τ * (∫ p : Space3, (φ p) ^ 2) +
      (τ - S.lam1) * (∫ p : Space3, φ p * S.u1 p) ^ 2 +
      (τ - S.lam2) * (∫ p : Space3, φ p * S.u2 p) ^ 2 := by
  set a₁ : ℝ := ∫ p : Space3, φ p * S.u1 p
  set a₂ : ℝ := ∫ p : Space3, φ p * S.u2 p
  let ψ : Space3 → ℝ := fun p => (φ p - a₁ * S.u1 p) - a₂ * S.u2 p
  let dψ : Space3 → Space3 :=
    fun p => sub3 (sub3 (dφ p) (smul3 a₁ (S.du1 p))) (smul3 a₂ (S.du2 p))
  have hψ : MemH1Zero3 Ω ψ dψ :=
    (hφ.sub (S.memH1_u1.smul a₁)).sub (S.memH1_u2.smul a₂)
  have hi_φ1 := hφ.integrable_mul S.memH1_u1
  have hi_φ2 := hφ.integrable_mul S.memH1_u2
  have hi_12 := S.memH1_u1.integrable_mul S.memH1_u2
  have hi_21 := S.memH1_u2.integrable_mul S.memH1_u1
  have horth21 : ∫ p : Space3, S.u2 p * S.u1 p = 0 := by
    have heq : (fun p : Space3 => S.u2 p * S.u1 p) = fun p => S.u1 p * S.u2 p := by ext p; ring
    rw [heq, S.orth_u1_u2]
  have hψ1 : ∫ p : Space3, ψ p * S.u1 p = 0 := by
    have heq : (fun p : Space3 => ψ p * S.u1 p) =
        fun p => (φ p * S.u1 p - a₁ * (S.u1 p) ^ 2) - a₂ * (S.u2 p * S.u1 p) := by
      ext p; dsimp only [ψ]; ring
    rw [heq, integral3_sub_fn (integrable3_sub_fn hi_φ1 (S.memH1_u1.integrable_sq.const_mul a₁))
        (hi_21.const_mul a₂),
      integral3_sub_fn hi_φ1 (S.memH1_u1.integrable_sq.const_mul a₁),
      integral_const_mul, integral_const_mul, S.norm_sq_u1, horth21]
    dsimp only [a₁]; ring
  have hψ2 : ∫ p : Space3, ψ p * S.u2 p = 0 := by
    have heq : (fun p : Space3 => ψ p * S.u2 p) =
        fun p => (φ p * S.u2 p - a₁ * (S.u1 p * S.u2 p)) - a₂ * (S.u2 p) ^ 2 := by
      ext p; dsimp only [ψ]; ring
    rw [heq, integral3_sub_fn (integrable3_sub_fn hi_φ2 (hi_12.const_mul a₁))
        (S.memH1_u2.integrable_sq.const_mul a₂),
      integral3_sub_fn hi_φ2 (hi_12.const_mul a₁),
      integral_const_mul, integral_const_mul, S.orth_u1_u2, S.norm_sq_u2]
    dsimp only [a₂]; ring
  have hτ_le := (mul_le_mul_of_nonneg_right hτ (integral_nonneg (fun _ => sq_nonneg _))).trans
    (S.rayleigh_lam3 ψ dψ hψ hψ1 hψ2)
  have hnorm_ψ :
      ∫ p : Space3, (ψ p) ^ 2 = (∫ p : Space3, (φ p) ^ 2) - a₁ ^ 2 - a₂ ^ 2 := by
    have heq : (fun p : Space3 => (ψ p) ^ 2) =
        fun p =>
          (((φ p) ^ 2 + a₁ ^ 2 * (S.u1 p) ^ 2) + a₂ ^ 2 * (S.u2 p) ^ 2) +
          ((-2 * a₁) * (φ p * S.u1 p) + (-2 * a₂) * (φ p * S.u2 p) +
            (2 * a₁ * a₂) * (S.u1 p * S.u2 p)) := by
      ext p; dsimp only [ψ]; ring
    have hiA := integrable3_add_fn
      (integrable3_add_fn hφ.integrable_sq (S.memH1_u1.integrable_sq.const_mul (a₁ ^ 2)))
      (S.memH1_u2.integrable_sq.const_mul (a₂ ^ 2))
    have hiB := integrable3_add_fn
      (integrable3_add_fn (hi_φ1.const_mul (-2 * a₁)) (hi_φ2.const_mul (-2 * a₂)))
      (hi_12.const_mul (2 * a₁ * a₂))
    rw [heq, integral3_add_fn hiA hiB,
      integral3_add_fn (integrable3_add_fn hφ.integrable_sq (S.memH1_u1.integrable_sq.const_mul (a₁ ^ 2)))
        (S.memH1_u2.integrable_sq.const_mul (a₂ ^ 2)),
      integral3_add_fn hφ.integrable_sq (S.memH1_u1.integrable_sq.const_mul (a₁ ^ 2)),
      integral3_add_fn (integrable3_add_fn (hi_φ1.const_mul (-2 * a₁)) (hi_φ2.const_mul (-2 * a₂)))
        (hi_12.const_mul (2 * a₁ * a₂)),
      integral3_add_fn (hi_φ1.const_mul (-2 * a₁)) (hi_φ2.const_mul (-2 * a₂)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, S.norm_sq_u1, S.norm_sq_u2, S.orth_u1_u2]
    dsimp only [a₁, a₂]; ring
  have hg1 : ∫ p : Space3, euclidDot3 (S.du1 p) (dφ p) = S.lam1 * a₁ := by
    rw [S.weak_eigen_u1 φ dφ hφ]
    have heq : (fun p : Space3 => S.u1 p * φ p) = fun p => φ p * S.u1 p := by ext p; ring
    rw [heq]
  have hg2 : ∫ p : Space3, euclidDot3 (S.du2 p) (dφ p) = S.lam2 * a₂ := by
    rw [S.weak_eigen_u2 φ dφ hφ]
    have heq : (fun p : Space3 => S.u2 p * φ p) = fun p => φ p * S.u2 p := by ext p; ring
    rw [heq]
  have henergy_ψ :
      ∫ p : Space3, euclidDot3 (dψ p) (dψ p) =
        (∫ p : Space3, euclidDot3 (dφ p) (dφ p)) - S.lam1 * a₁ ^ 2 - S.lam2 * a₂ ^ 2 := by
    have heq : (fun p : Space3 => euclidDot3 (dψ p) (dψ p)) =
        fun p =>
          ((euclidDot3 (dφ p) (dφ p) + a₁ ^ 2 * euclidDot3 (S.du1 p) (S.du1 p)) +
            a₂ ^ 2 * euclidDot3 (S.du2 p) (S.du2 p)) +
          ((-2 * a₁) * euclidDot3 (S.du1 p) (dφ p) + (-2 * a₂) * euclidDot3 (S.du2 p) (dφ p) +
            (2 * a₁ * a₂) * euclidDot3 (S.du1 p) (S.du2 p)) := by
      ext p; dsimp only [dψ, sub3, smul3, euclidDot3]; ring
    have hi_g0 := hφ.integrable_grad_dot hφ
    have hi_g1 := S.memH1_u1.integrable_grad_dot S.memH1_u1
    have hi_g2 := S.memH1_u2.integrable_grad_dot S.memH1_u2
    have hi_g10 := S.memH1_u1.integrable_grad_dot hφ
    have hi_g20 := S.memH1_u2.integrable_grad_dot hφ
    have hi_g12 := S.memH1_u1.integrable_grad_dot S.memH1_u2
    have hiA := integrable3_add_fn
      (integrable3_add_fn hi_g0 (hi_g1.const_mul (a₁ ^ 2))) (hi_g2.const_mul (a₂ ^ 2))
    have hiB := integrable3_add_fn
      (integrable3_add_fn (hi_g10.const_mul (-2 * a₁)) (hi_g20.const_mul (-2 * a₂)))
      (hi_g12.const_mul (2 * a₁ * a₂))
    rw [heq, integral3_add_fn hiA hiB,
      integral3_add_fn (integrable3_add_fn hi_g0 (hi_g1.const_mul (a₁ ^ 2))) (hi_g2.const_mul (a₂ ^ 2)),
      integral3_add_fn hi_g0 (hi_g1.const_mul (a₁ ^ 2)),
      integral3_add_fn (integrable3_add_fn (hi_g10.const_mul (-2 * a₁)) (hi_g20.const_mul (-2 * a₂)))
        (hi_g12.const_mul (2 * a₁ * a₂)),
      integral3_add_fn (hi_g10.const_mul (-2 * a₁)) (hi_g20.const_mul (-2 * a₂)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, S.energy_u1, S.energy_u2, hg1, hg2, S.energy_orth_u1_u2]
    ring
  rw [hnorm_ψ, henergy_ψ] at hτ_le
  linarith

/-- Generic mixed eigenfunction directional-derivative skew-symmetry on `Ω ⊂ ℝ³`:
for any two orthogonal weak eigenfunctions `(u, lam)` and `(w, lam')` in `MemH1Zero3 Ω`,
`∫ u ⟨e, dw⟩ = ((lam' - lam) / 2) * ∫ ⟨e, p⟩ (u w)` and
`∫ w ⟨e, du⟩ = -((lam' - lam) / 2) * ∫ ⟨e, p⟩ (u w)`. -/
theorem mixed_eigenpair_dirDeriv_eq3
    {u w : Space3 → ℝ} {du dw : Space3 → Space3} {lam lam' : ℝ}
    (hbdd : Bornology.IsBounded Ω)
    (hu : MemH1Zero3 Ω u du) (hw : MemH1Zero3 Ω w dw)
    (heig_u : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
      MemH1Zero3 Ω φ dφ → ∫ p : Space3, euclidDot3 (du p) (dφ p) = lam * ∫ p : Space3, u p * φ p)
    (heig_w : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
      MemH1Zero3 Ω φ dφ → ∫ p : Space3, euclidDot3 (dw p) (dφ p) = lam' * ∫ p : Space3, w p * φ p)
    (e : Space3) :
    (∫ p : Space3, u p * euclidDot3 e (dw p) =
      ((lam' - lam) / 2) * ∫ p : Space3, euclidDot3 e p * (u p * w p)) ∧
    (∫ p : Space3, w p * euclidDot3 e (du p) =
      -((lam' - lam) / 2) * ∫ p : Space3, euclidDot3 e p * (u p * w p)) := by
  let a : Space3 → ℝ := fun p => euclidDot3 e p - 0
  have hau := hu.affine_mul hbdd e 0
  have haw := hw.affine_mul hbdd e 0
  have h_w := heig_w _ _ hau
  have h_u := heig_u _ _ haw
  have hi1 := hu.integrable_mul_dirDeriv hw e
  have hi2 := hw.integrable_mul_dirDeriv hu e
  have hsub_ibp :
      (∫ p : Space3, u p * euclidDot3 e (dw p)) +
        (∫ p : Space3, w p * euclidDot3 e (du p)) = 0 := by
    have h0 := (hu.mul_memW11Zero hw).integral_dirDeriv_eq_zero e
    have heq :
        (fun p : Space3 => euclidDot3 e (add3 (smul3 (u p) (dw p)) (smul3 (w p) (du p)))) =
          fun p => u p * euclidDot3 e (dw p) + w p * euclidDot3 e (du p) := by
      ext p; unfold euclidDot3 add3 smul3; ring
    rw [heq, integral3_add_fn hi1 hi2] at h0
    exact h0
  have hi_mid : Integrable (fun p => euclidDot3 e p * euclidDot3 (du p) (dw p)) := by
    have h1 := hau.integrable_grad_dot hw
    have heq :
        (fun p : Space3 => euclidDot3 e p * euclidDot3 (du p) (dw p)) =
          fun p =>
            euclidDot3 (add3 (smul3 (u p) e) (smul3 (a p) (du p))) (dw p) -
              u p * euclidDot3 e (dw p) := by
      ext p; dsimp only [a, euclidDot3, add3, smul3]; ring
    rw [heq]; exact h1.sub hi1
  have hlhs_w :
      (fun p : Space3 => euclidDot3 (dw p) (add3 (smul3 (u p) e) (smul3 (a p) (du p)))) =
        fun p => u p * euclidDot3 e (dw p) + euclidDot3 e p * euclidDot3 (du p) (dw p) := by
    ext p; dsimp only [a, euclidDot3, add3, smul3]; ring
  have hlhs_u :
      (fun p : Space3 => euclidDot3 (du p) (add3 (smul3 (w p) e) (smul3 (a p) (dw p)))) =
        fun p => w p * euclidDot3 e (du p) + euclidDot3 e p * euclidDot3 (du p) (dw p) := by
    ext p; dsimp only [a, euclidDot3, add3, smul3]; ring
  have hrhs_w : (fun p : Space3 => w p * (a p * u p)) =
      fun p => euclidDot3 e p * (u p * w p) := by ext p; dsimp only [a]; ring
  have hrhs_u : (fun p : Space3 => u p * (a p * w p)) =
      fun p => euclidDot3 e p * (u p * w p) := by ext p; dsimp only [a]; ring
  rw [hlhs_w, integral3_add_fn hi1 hi_mid, hrhs_w] at h_w
  rw [hlhs_u, integral3_add_fn hi2 hi_mid, hrhs_u] at h_u
  constructor <;> linarith

lemma mixed_eigen_dirDeriv_eq (e : Space3) :
    (∫ p : Space3, S.u1 p * euclidDot3 e (S.du2 p) =
      ((S.lam2 - S.lam1) / 2) * ∫ p : Space3, euclidDot3 e p * (S.u1 p * S.u2 p)) ∧
    (∫ p : Space3, S.u2 p * euclidDot3 e (S.du1 p) =
      -((S.lam2 - S.lam1) / 2) * ∫ p : Space3, euclidDot3 e p * (S.u1 p * S.u2 p)) :=
  mixed_eigenpair_dirDeriv_eq3 S.isBounded_domain S.memH1_u1 S.memH1_u2
    S.weak_eigen_u1 S.weak_eigen_u2 e

/-- **Thompson's 1969 Universal 3D Bound (`m = 1` Yang)**:
Every bounded open three-dimensional domain `Ω ⊂ ℝ³` satisfies `3 * lam2 ≤ 7 * lam1`
(`lam2 / lam1 ≤ 7 / 3`), proved unconditionally from first principles. -/
theorem thompson_second_eigenvalue_le : 3 * S.lam2 ≤ 7 * S.lam1 := by
  have single_axis {e : Space3} (he : euclidDot3 e e = 1) :
      S.lam2 - S.lam1 ≤ 4 * ∫ p : Space3, (euclidDot3 e (S.du1 p)) ^ 2 := by
    let a : Space3 → ℝ := fun p => euclidDot3 e p - 0
    have hau := S.memH1_u1.affine_mul S.isBounded_domain e 0
    set b₁ : ℝ := ∫ p : Space3, (a p * S.u1 p) * S.u1 p
    let φ : Space3 → ℝ := fun p => a p * S.u1 p - b₁ * S.u1 p
    let dφ : Space3 → Space3 :=
      fun p => sub3 (add3 (smul3 (S.u1 p) e) (smul3 (a p) (S.du1 p))) (smul3 b₁ (S.du1 p))
    have hφ : MemH1Zero3 Ω φ dφ := hau.sub (S.memH1_u1.smul b₁)
    have hφ_u1 : ∫ p : Space3, φ p * S.u1 p = 0 := by
      have heq : (fun p : Space3 => φ p * S.u1 p) =
          fun p => (a p * S.u1 p) * S.u1 p - b₁ * (S.u1 p) ^ 2 := by ext p; dsimp only [φ]; ring
      rw [heq, integral3_sub_fn (hau.integrable_mul S.memH1_u1)
        (S.memH1_u1.integrable_sq.const_mul b₁), integral_const_mul, S.norm_sq_u1]
      dsimp only [b₁]; ring
    have hrr := S.rayleigh_lam2 φ dφ hφ hφ_u1
    have haφ := hφ.affine_mul S.isBounded_domain e 0
    have heig_aφ := S.weak_eigen_u1 _ _ haφ
    have heig_uφ : ∫ p : Space3, euclidDot3 (S.du1 p) (dφ p) = 0 := by
      rw [S.weak_eigen_u1 φ dφ hφ]
      have heq : (fun p : Space3 => S.u1 p * φ p) = fun p => φ p * S.u1 p := by ext p; ring
      rw [heq, hφ_u1, mul_zero]
    have huφ_ibp :
        (∫ p : Space3, S.u1 p * euclidDot3 e (dφ p)) +
          (∫ p : Space3, φ p * euclidDot3 e (S.du1 p)) = 0 := by
      have h0 := (S.memH1_u1.mul_memW11Zero hφ).integral_dirDeriv_eq_zero e
      have heq :
          (fun p : Space3 => euclidDot3 e (add3 (smul3 (S.u1 p) (dφ p)) (smul3 (φ p) (S.du1 p)))) =
            fun p => S.u1 p * euclidDot3 e (dφ p) + φ p * euclidDot3 e (S.du1 p) := by
        ext p; unfold euclidDot3 add3 smul3; ring
      rw [heq, integral3_add_fn (S.memH1_u1.integrable_mul_dirDeriv hφ e)
        (hφ.integrable_mul_dirDeriv S.memH1_u1 e)] at h0
      exact h0
    have hau_φ : ∫ p : Space3, S.u1 p * (a p * φ p) = ∫ p : Space3, (φ p) ^ 2 := by
      have heq : (fun p : Space3 => (φ p) ^ 2) =
          fun p => S.u1 p * (a p * φ p) - b₁ * (φ p * S.u1 p) := by ext p; dsimp only [φ]; ring
      rw [heq, integral3_sub_fn (S.memH1_u1.integrable_mul haφ)
        ((hφ.integrable_mul S.memH1_u1).const_mul b₁), integral_const_mul, hφ_u1]; ring
    have henergy_φ :
        ∫ p : Space3, euclidDot3 (dφ p) (dφ p) =
          S.lam1 * (∫ p : Space3, (φ p) ^ 2) - 2 * (∫ p : Space3, φ p * euclidDot3 e (S.du1 p)) := by
      have h1 :
          ∫ p : Space3, euclidDot3 (dφ p) (dφ p) =
            ∫ p : Space3, euclidDot3 (add3 (smul3 (S.u1 p) e) (smul3 (a p) (S.du1 p))) (dφ p) := by
        have heq : (fun p : Space3 => euclidDot3 (dφ p) (dφ p)) =
            fun p => euclidDot3 (add3 (smul3 (S.u1 p) e) (smul3 (a p) (S.du1 p))) (dφ p) -
              b₁ * euclidDot3 (S.du1 p) (dφ p) := by
          ext p; dsimp only [dφ, sub3, smul3, euclidDot3]; ring
        rw [heq, integral3_sub_fn (hau.integrable_grad_dot hφ)
          ((S.memH1_u1.integrable_grad_dot hφ).const_mul b₁), integral_const_mul, heig_uφ]; ring
      have h2 :
          (fun p : Space3 => euclidDot3 (add3 (smul3 (S.u1 p) e) (smul3 (a p) (S.du1 p))) (dφ p)) =
            fun p => (S.u1 p * euclidDot3 e (dφ p) - φ p * euclidDot3 e (S.du1 p)) +
              euclidDot3 (S.du1 p) (add3 (smul3 (φ p) e) (smul3 (a p) (dφ p))) := by
        ext p; dsimp only [euclidDot3, add3, smul3]; ring
      rw [h1, h2, integral3_add_fn
        (integrable3_sub_fn (S.memH1_u1.integrable_mul_dirDeriv hφ e)
          (hφ.integrable_mul_dirDeriv S.memH1_u1 e))
        (S.memH1_u1.integrable_grad_dot haφ),
        integral3_sub_fn (S.memH1_u1.integrable_mul_dirDeriv hφ e)
          (hφ.integrable_mul_dirDeriv S.memH1_u1 e),
        heig_aφ, hau_φ]
      linarith [huφ_ibp]
    have hu_du : ∫ p : Space3, S.u1 p * euclidDot3 e (S.du1 p) = 0 := by
      have h0 := (S.memH1_u1.mul_memW11Zero S.memH1_u1).integral_dirDeriv_eq_zero e
      have heq :
          (fun p : Space3 => euclidDot3 e (add3 (smul3 (S.u1 p) (S.du1 p))
            (smul3 (S.u1 p) (S.du1 p)))) =
            fun p => 2 * (S.u1 p * euclidDot3 e (S.du1 p)) := by
        ext p; unfold euclidDot3 add3 smul3; ring
      rw [heq, integral_const_mul] at h0; linarith
    have hau_du : ∫ p : Space3, (a p * S.u1 p) * euclidDot3 e (S.du1 p) = -(1 / 2 : ℝ) := by
      obtain ⟨_, hibp⟩ :=
        (S.memH1_u1.mul_memW11Zero S.memH1_u1).integral_affine_mul_dirDeriv
          S.isBounded_domain e 0 e
      have hsq : (fun p : Space3 => S.u1 p * S.u1 p) = fun p => (S.u1 p) ^ 2 := by ext p; ring
      rw [he, hsq, S.norm_sq_u1, mul_one] at hibp
      have heq :
          (fun p : Space3 => (euclidDot3 e p - 0) *
            euclidDot3 e (add3 (smul3 (S.u1 p) (S.du1 p)) (smul3 (S.u1 p) (S.du1 p)))) =
            fun p => 2 * ((a p * S.u1 p) * euclidDot3 e (S.du1 p)) := by
        ext p; dsimp only [a, euclidDot3, add3, smul3]; ring
      rw [heq, integral_const_mul] at hibp; linarith
    have hphi_du : ∫ p : Space3, φ p * euclidDot3 e (S.du1 p) = -(1 / 2 : ℝ) := by
      have heq : (fun p : Space3 => φ p * euclidDot3 e (S.du1 p)) =
          fun p => (a p * S.u1 p) * euclidDot3 e (S.du1 p) -
            b₁ * (S.u1 p * euclidDot3 e (S.du1 p)) := by ext p; dsimp only [φ]; ring
      rw [heq, integral3_sub_fn (hau.integrable_mul_dirDeriv S.memH1_u1 e)
        ((S.memH1_u1.integrable_mul_dirDeriv S.memH1_u1 e).const_mul b₁),
        integral_const_mul, hau_du, hu_du]; ring
    set δ : ℝ := S.lam2 - S.lam1
    have hδ_nn : 0 ≤ δ := sub_nonneg.mpr S.lam1_le_lam2
    have hkey : δ * ∫ p : Space3, (φ p) ^ 2 ≤ 1 := by
      dsimp only [δ]; linarith [hrr, henergy_φ, hphi_du]
    have hsq_nn : 0 ≤ ∫ p : Space3, ((δ / 2) * φ p + euclidDot3 e (S.du1 p)) ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hexp :
        (fun p : Space3 => ((δ / 2) * φ p + euclidDot3 e (S.du1 p)) ^ 2) =
          fun p => ((δ ^ 2 / 4) * (φ p) ^ 2 + δ * (φ p * euclidDot3 e (S.du1 p))) +
            (euclidDot3 e (S.du1 p)) ^ 2 := by ext p; ring
    have hi1 := hφ.integrable_sq.const_mul (δ ^ 2 / 4)
    have hi2 := (hφ.integrable_mul_dirDeriv S.memH1_u1 e).const_mul δ
    have hi3 := S.memH1_u1.integrable_dirDeriv_sq e
    rw [hexp, integral3_add_fn (integrable3_add_fn hi1 hi2) hi3, integral3_add_fn hi1 hi2,
      integral_const_mul, integral_const_mul, hphi_du] at hsq_nn
    have hmul := mul_le_mul_of_nonneg_left hkey hδ_nn
    nlinarith [hsq_nn, hmul]
  have hx := single_axis (by norm_num [euclidDot3] : euclidDot3 (1, 0, 0) (1, 0, 0) = 1)
  have hy := single_axis (by norm_num [euclidDot3] : euclidDot3 (0, 1, 0) (0, 1, 0) = 1)
  have hz := single_axis (by norm_num [euclidDot3] : euclidDot3 (0, 0, 1) (0, 0, 1) = 1)
  have hgrad :
      (∫ p : Space3, (euclidDot3 (1, 0, 0) (S.du1 p)) ^ 2) +
      (∫ p : Space3, (euclidDot3 (0, 1, 0) (S.du1 p)) ^ 2) +
      (∫ p : Space3, (euclidDot3 (0, 0, 1) (S.du1 p)) ^ 2) = S.lam1 := by
    have ix := S.memH1_u1.integrable_dirDeriv_sq (1, 0, 0)
    have iy := S.memH1_u1.integrable_dirDeriv_sq (0, 1, 0)
    have iz := S.memH1_u1.integrable_dirDeriv_sq (0, 0, 1)
    rw [← integral3_add_fn ix iy, ← integral3_add_fn (integrable3_add_fn ix iy) iz,
      ← S.energy_u1]
    congr 1; ext p; unfold euclidDot3; ring
  linarith

theorem thompson_second_eigenvalue_ratio_le : S.lam2 / S.lam1 ≤ 7 / 3 := by
  rw [div_le_div_iff₀ S.lam1_pos (by norm_num)]
  linarith [S.thompson_second_eigenvalue_le]

end DirichletFirst3Spectrum3D

namespace DirichletFirst3Spectrum3D

variable {Ω : Set Space3} (S : DirichletFirst3Spectrum3D Ω)

private lemma yang_m2_single_axis
    {u other : Space3 → ℝ} {du dother : Space3 → Space3} {lam lam' : ℝ}
    (hu : MemH1Zero3 Ω u du) (ho : MemH1Zero3 Ω other dother)
    (hnorm_u : ∫ p : Space3, (u p) ^ 2 = 1)
    (hnorm_o : ∫ p : Space3, (other p) ^ 2 = 1)
    (horth : ∫ p : Space3, u p * other p = 0)
    (heig_u : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
      MemH1Zero3 Ω φ dφ → ∫ p : Space3, euclidDot3 (du p) (dφ p) = lam * ∫ p : Space3, u p * φ p)
    (heig_o : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
      MemH1Zero3 Ω φ dφ → ∫ p : Space3, euclidDot3 (dother p) (dφ p) = lam' * ∫ p : Space3, other p * φ p)
    (hrr : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
      MemH1Zero3 Ω φ dφ →
      (∫ p : Space3, φ p * u p = 0) →
      (∫ p : Space3, φ p * other p = 0) →
      S.lam3 * ∫ p : Space3, (φ p) ^ 2 ≤ ∫ p : Space3, euclidDot3 (dφ p) (dφ p))
    (hlam_le : lam ≤ S.lam3)
    {e : Space3} (he_unit : euclidDot3 e e = 1)
    (hc_cross : ∫ p : Space3, other p * euclidDot3 e (du p) =
      ((lam - lam') / 2) * ∫ p : Space3, euclidDot3 e p * (u p * other p)) :
    (S.lam3 - lam) *
        (1 + (lam - lam') * (∫ p : Space3, euclidDot3 e p * (u p * other p)) ^ 2) ≤
      4 * (∫ p : Space3, (euclidDot3 e (du p)) ^ 2) -
        (lam - lam') ^ 2 * (∫ p : Space3, euclidDot3 e p * (u p * other p)) ^ 2 := by
  let a : Space3 → ℝ := fun p => euclidDot3 e p - 0
  have hau := hu.affine_mul S.isBounded_domain e 0
  set b₁ : ℝ := ∫ p : Space3, (a p * u p) * u p
  set b₂ : ℝ := ∫ p : Space3, (a p * u p) * other p
  have hb₂_eq : b₂ = ∫ p : Space3, euclidDot3 e p * (u p * other p) := by
    dsimp only [b₂, a]; congr 1; ext p; ring
  let φ : Space3 → ℝ := fun p => (a p * u p - b₁ * u p) - b₂ * other p
  let dφ : Space3 → Space3 :=
    fun p => sub3 (sub3 (add3 (smul3 (u p) e) (smul3 (a p) (du p))) (smul3 b₁ (du p)))
      (smul3 b₂ (dother p))
  have hφ : MemH1Zero3 Ω φ dφ := (hau.sub (hu.smul b₁)).sub (ho.smul b₂)
  have horth_ou : ∫ p : Space3, other p * u p = 0 := by
    have heq : (fun p : Space3 => other p * u p) = fun p => u p * other p := by ext p; ring
    rw [heq, horth]
  have hφ_u : ∫ p : Space3, φ p * u p = 0 := by
    have heq : (fun p : Space3 => φ p * u p) =
        fun p => ((a p * u p) * u p - b₁ * (u p) ^ 2) - b₂ * (other p * u p) := by
      ext p; dsimp only [φ]; ring
    rw [heq, integral3_sub_fn (integrable3_sub_fn (hau.integrable_mul hu) (hu.integrable_sq.const_mul b₁))
      ((ho.integrable_mul hu).const_mul b₂),
      integral3_sub_fn (hau.integrable_mul hu) (hu.integrable_sq.const_mul b₁),
      integral_const_mul, integral_const_mul, hnorm_u, horth_ou]
    dsimp only [b₁]; ring
  have hφ_o : ∫ p : Space3, φ p * other p = 0 := by
    have heq : (fun p : Space3 => φ p * other p) =
        fun p => ((a p * u p) * other p - b₁ * (u p * other p)) - b₂ * (other p) ^ 2 := by
      ext p; dsimp only [φ]; ring
    rw [heq, integral3_sub_fn (integrable3_sub_fn (hau.integrable_mul ho) ((hu.integrable_mul ho).const_mul b₁))
      (ho.integrable_sq.const_mul b₂),
      integral3_sub_fn (hau.integrable_mul ho) ((hu.integrable_mul ho).const_mul b₁),
      integral_const_mul, integral_const_mul, horth, hnorm_o]
    dsimp only [b₂]; ring
  have hrr_φ := hrr φ dφ hφ hφ_u hφ_o
  have haφ := hφ.affine_mul S.isBounded_domain e 0
  have heig_aφ := heig_u _ _ haφ
  have heig_uφ : ∫ p : Space3, euclidDot3 (du p) (dφ p) = 0 := by
    rw [heig_u φ dφ hφ]
    have heq : (fun p : Space3 => u p * φ p) = fun p => φ p * u p := by ext p; ring
    rw [heq, hφ_u, mul_zero]
  have heig_oφ : ∫ p : Space3, euclidDot3 (dother p) (dφ p) = 0 := by
    rw [heig_o φ dφ hφ]
    have heq : (fun p : Space3 => other p * φ p) = fun p => φ p * other p := by ext p; ring
    rw [heq, hφ_o, mul_zero]
  have huφ_ibp :
      (∫ p : Space3, u p * euclidDot3 e (dφ p)) + (∫ p : Space3, φ p * euclidDot3 e (du p)) = 0 := by
    have h0 := (hu.mul_memW11Zero hφ).integral_dirDeriv_eq_zero e
    have heq :
        (fun p : Space3 => euclidDot3 e (add3 (smul3 (u p) (dφ p)) (smul3 (φ p) (du p)))) =
          fun p => u p * euclidDot3 e (dφ p) + φ p * euclidDot3 e (du p) := by
      ext p; unfold euclidDot3 add3 smul3; ring
    rw [heq, integral3_add_fn (hu.integrable_mul_dirDeriv hφ e) (hφ.integrable_mul_dirDeriv hu e)] at h0
    exact h0
  have hau_φ : ∫ p : Space3, u p * (a p * φ p) = ∫ p : Space3, (φ p) ^ 2 := by
    have heq : (fun p : Space3 => (φ p) ^ 2) =
        fun p => (u p * (a p * φ p) - b₁ * (φ p * u p)) - b₂ * (φ p * other p) := by
      ext p; dsimp only [φ]; ring
    rw [heq, integral3_sub_fn
      (integrable3_sub_fn (hu.integrable_mul haφ) ((hφ.integrable_mul hu).const_mul b₁))
      ((hφ.integrable_mul ho).const_mul b₂),
      integral3_sub_fn (hu.integrable_mul haφ) ((hφ.integrable_mul hu).const_mul b₁),
      integral_const_mul, integral_const_mul, hφ_u, hφ_o]; ring
  have henergy_φ :
      ∫ p : Space3, euclidDot3 (dφ p) (dφ p) =
        lam * (∫ p : Space3, (φ p) ^ 2) - 2 * (∫ p : Space3, φ p * euclidDot3 e (du p)) := by
    have h1 :
        ∫ p : Space3, euclidDot3 (dφ p) (dφ p) =
          ∫ p : Space3, euclidDot3 (add3 (smul3 (u p) e) (smul3 (a p) (du p))) (dφ p) := by
      have heq : (fun p : Space3 => euclidDot3 (dφ p) (dφ p)) =
          fun p =>
            (euclidDot3 (add3 (smul3 (u p) e) (smul3 (a p) (du p))) (dφ p) -
              b₁ * euclidDot3 (du p) (dφ p)) - b₂ * euclidDot3 (dother p) (dφ p) := by
        ext p; dsimp only [dφ, sub3, smul3, euclidDot3]; ring
      rw [heq, integral3_sub_fn
        (integrable3_sub_fn (hau.integrable_grad_dot hφ) ((hu.integrable_grad_dot hφ).const_mul b₁))
        ((ho.integrable_grad_dot hφ).const_mul b₂),
        integral3_sub_fn (hau.integrable_grad_dot hφ) ((hu.integrable_grad_dot hφ).const_mul b₁),
        integral_const_mul, integral_const_mul, heig_uφ, heig_oφ]; ring
    have h2 :
        (fun p : Space3 => euclidDot3 (add3 (smul3 (u p) e) (smul3 (a p) (du p))) (dφ p)) =
          fun p => (u p * euclidDot3 e (dφ p) - φ p * euclidDot3 e (du p)) +
            euclidDot3 (du p) (add3 (smul3 (φ p) e) (smul3 (a p) (dφ p))) := by
      ext p; dsimp only [euclidDot3, add3, smul3]; ring
    rw [h1, h2, integral3_add_fn
      (integrable3_sub_fn (hu.integrable_mul_dirDeriv hφ e) (hφ.integrable_mul_dirDeriv hu e))
      (hu.integrable_grad_dot haφ),
      integral3_sub_fn (hu.integrable_mul_dirDeriv hφ e) (hφ.integrable_mul_dirDeriv hu e),
      heig_aφ, hau_φ]
    linarith [huφ_ibp]
  have hu_du_zero : ∫ p : Space3, u p * euclidDot3 e (du p) = 0 := by
    have h0 := (hu.mul_memW11Zero hu).integral_dirDeriv_eq_zero e
    have heq :
        (fun p : Space3 => euclidDot3 e (add3 (smul3 (u p) (du p)) (smul3 (u p) (du p)))) =
          fun p => 2 * (u p * euclidDot3 e (du p)) := by ext p; unfold euclidDot3 add3 smul3; ring
    rw [heq, integral_const_mul] at h0; linarith
  have hau_du : ∫ p : Space3, (a p * u p) * euclidDot3 e (du p) = -(1 / 2 : ℝ) := by
    obtain ⟨_, hibp⟩ :=
      (hu.mul_memW11Zero hu).integral_affine_mul_dirDeriv S.isBounded_domain e 0 e
    have hsq : (fun p : Space3 => u p * u p) = fun p => (u p) ^ 2 := by ext p; ring
    rw [he_unit, hsq, hnorm_u, mul_one] at hibp
    have heq :
        (fun p : Space3 => (euclidDot3 e p - 0) *
          euclidDot3 e (add3 (smul3 (u p) (du p)) (smul3 (u p) (du p)))) =
          fun p => 2 * ((a p * u p) * euclidDot3 e (du p)) := by
      ext p; dsimp only [a, euclidDot3, add3, smul3]; ring
    rw [heq, integral_const_mul] at hibp; linarith
  have hphi_du :
      -2 * (∫ p : Space3, φ p * euclidDot3 e (du p)) = 1 + (lam - lam') * b₂ ^ 2 := by
    have heq : (fun p : Space3 => φ p * euclidDot3 e (du p)) =
        fun p => ((a p * u p) * euclidDot3 e (du p) - b₁ * (u p * euclidDot3 e (du p))) -
          b₂ * (other p * euclidDot3 e (du p)) := by ext p; dsimp only [φ]; ring
    rw [heq, integral3_sub_fn
      (integrable3_sub_fn (hau.integrable_mul_dirDeriv hu e)
        ((hu.integrable_mul_dirDeriv hu e).const_mul b₁))
      ((ho.integrable_mul_dirDeriv hu e).const_mul b₂),
      integral3_sub_fn (hau.integrable_mul_dirDeriv hu e)
        ((hu.integrable_mul_dirDeriv hu e).const_mul b₁),
      integral_const_mul, integral_const_mul, hau_du, hu_du_zero, hc_cross, ← hb₂_eq]
    ring
  set c_o : ℝ := ∫ p : Space3, other p * euclidDot3 e (du p)
  have hc_o_eq : c_o = ((lam - lam') / 2) * b₂ := by rw [hc_cross, ← hb₂_eq]
  let ψ : Space3 → ℝ := fun p => euclidDot3 e (du p) - c_o * other p
  have hdu_asm := hu.aestronglyMeasurable_dirDeriv e
  have hdu_sq := hu.integrable_dirDeriv_sq e
  have hi_odu := ho.integrable_mul_dirDeriv hu e
  have hnorm_ψ :
      ∫ p : Space3, (ψ p) ^ 2 = (∫ p : Space3, (euclidDot3 e (du p)) ^ 2) - c_o ^ 2 := by
    have heq : (fun p : Space3 => (ψ p) ^ 2) =
        fun p => ((euclidDot3 e (du p)) ^ 2 + c_o ^ 2 * (other p) ^ 2) -
          (2 * c_o) * (other p * euclidDot3 e (du p)) := by ext p; dsimp only [ψ]; ring
    rw [heq, integral3_sub_fn (integrable3_add_fn hdu_sq (ho.integrable_sq.const_mul (c_o ^ 2)))
      (hi_odu.const_mul (2 * c_o)),
      integral3_add_fn hdu_sq (ho.integrable_sq.const_mul (c_o ^ 2)),
      integral_const_mul, integral_const_mul, hnorm_o]
    dsimp only [c_o]; ring
  have hφ_ψ : ∫ p : Space3, φ p * ψ p = ∫ p : Space3, φ p * euclidDot3 e (du p) := by
    have heq : (fun p : Space3 => φ p * ψ p) =
        fun p => φ p * euclidDot3 e (du p) - c_o * (φ p * other p) := by
      ext p; dsimp only [ψ]; ring
    rw [heq, integral3_sub_fn (hφ.integrable_mul_dirDeriv hu e)
      ((hφ.integrable_mul ho).const_mul c_o), integral_const_mul, hφ_o, mul_zero, sub_zero]
  set δ : ℝ := S.lam3 - lam
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hlam_le
  have hsq_nn : 0 ≤ ∫ p : Space3, ((δ / 2) * φ p + ψ p) ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hψ_sq_int : Integrable (fun p => (ψ p) ^ 2) := by
    have heq : (fun p : Space3 => (ψ p) ^ 2) =
        fun p => ((euclidDot3 e (du p)) ^ 2 + c_o ^ 2 * (other p) ^ 2) -
          (2 * c_o) * (other p * euclidDot3 e (du p)) := by ext p; dsimp only [ψ]; ring
    rw [heq]
    exact (integrable3_add_fn hdu_sq (ho.integrable_sq.const_mul (c_o ^ 2))).sub
      (hi_odu.const_mul (2 * c_o))
  have hψ_asm : AEStronglyMeasurable ψ volume :=
    (hdu_asm.sub (ho.aestronglyMeasurable_val.const_mul c_o)).congr (ae_of_all _ (fun _ => rfl))
  have hi_φψ : Integrable (fun p => φ p * ψ p) :=
    integrable3_mul_of_integrable_sq hφ.aestronglyMeasurable_val hψ_asm hφ.integrable_sq hψ_sq_int
  have hexp : (fun p : Space3 => ((δ / 2) * φ p + ψ p) ^ 2) =
      fun p => ((δ ^ 2 / 4) * (φ p) ^ 2 + δ * (φ p * ψ p)) + (ψ p) ^ 2 := by ext p; ring
  rw [hexp,
    integral3_add_fn (integrable3_add_fn (hφ.integrable_sq.const_mul (δ ^ 2 / 4))
      (hi_φψ.const_mul δ)) hψ_sq_int,
    integral3_add_fn (hφ.integrable_sq.const_mul (δ ^ 2 / 4)) (hi_φψ.const_mul δ),
    integral_const_mul, integral_const_mul, hφ_ψ, hnorm_ψ] at hsq_nn
  have hkey1 : δ * ∫ p : Space3, (φ p) ^ 2 ≤ -2 * ∫ p : Space3, φ p * euclidDot3 e (du p) := by
    dsimp only [δ]; linarith [hrr_φ, henergy_φ]
  have hmul_key := mul_le_mul_of_nonneg_left hkey1 hδ_nn
  rw [← hb₂_eq]; rw [hc_o_eq] at hsq_nn
  nlinarith [hsq_nn, hmul_key, hphi_du]

/-- **Yang's First Inequality in 3D ($n = 3, m = 2$)** proved from first principles:
`(lam3 - lam1) * (3 * lam3 - 7 * lam1) + (lam3 - lam2) * (3 * lam3 - 7 * lam2) ≤ 0`. -/
theorem yang_first_inequality_3d_m2 :
    (S.lam3 - S.lam1) * (3 * S.lam3 - 7 * S.lam1) +
      (S.lam3 - S.lam2) * (3 * S.lam3 - 7 * S.lam2) ≤ 0 := by
  have horth21 : ∫ p : Space3, S.u2 p * S.u1 p = 0 := by
    have heq : (fun p : Space3 => S.u2 p * S.u1 p) = fun p => S.u1 p * S.u2 p := by ext p; ring
    rw [heq, S.orth_u1_u2]
  have hrr_swap : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
      MemH1Zero3 Ω φ dφ →
      (∫ p : Space3, φ p * S.u2 p = 0) →
      (∫ p : Space3, φ p * S.u1 p = 0) →
      S.lam3 * ∫ p : Space3, (φ p) ^ 2 ≤ ∫ p : Space3, euclidDot3 (dφ p) (dφ p) :=
    fun φ dφ hφ h2 h1 => S.rayleigh_lam3 φ dφ hφ h1 h2
  have hlam1_le : S.lam1 ≤ S.lam3 := S.lam1_le_lam2.trans S.lam2_le_lam3
  have axis_pair (e : Space3) (he : euclidDot3 e e = 1) :
      ((S.lam3 - S.lam1) *
          (1 + (S.lam1 - S.lam2) * (∫ p : Space3, euclidDot3 e p * (S.u1 p * S.u2 p)) ^ 2) ≤
        4 * (∫ p : Space3, (euclidDot3 e (S.du1 p)) ^ 2) -
          (S.lam1 - S.lam2) ^ 2 * (∫ p : Space3, euclidDot3 e p * (S.u1 p * S.u2 p)) ^ 2) ∧
      ((S.lam3 - S.lam2) *
          (1 + (S.lam2 - S.lam1) * (∫ p : Space3, euclidDot3 e p * (S.u1 p * S.u2 p)) ^ 2) ≤
        4 * (∫ p : Space3, (euclidDot3 e (S.du2 p)) ^ 2) -
          (S.lam2 - S.lam1) ^ 2 * (∫ p : Space3, euclidDot3 e p * (S.u1 p * S.u2 p)) ^ 2) := by
    have hm := S.mixed_eigen_dirDeriv_eq e
    have hc1 : ∫ p : Space3, S.u2 p * euclidDot3 e (S.du1 p) =
        ((S.lam1 - S.lam2) / 2) * ∫ p : Space3, euclidDot3 e p * (S.u1 p * S.u2 p) := by
      linarith [hm.2]
    have hcomm :
        ∫ p : Space3, euclidDot3 e p * (S.u2 p * S.u1 p) =
          ∫ p : Space3, euclidDot3 e p * (S.u1 p * S.u2 p) := by congr 1; ext p; ring
    have hc2 : ∫ p : Space3, S.u1 p * euclidDot3 e (S.du2 p) =
        ((S.lam2 - S.lam1) / 2) * ∫ p : Space3, euclidDot3 e p * (S.u2 p * S.u1 p) := by
      rw [hcomm]; exact hm.1
    refine ⟨S.yang_m2_single_axis S.memH1_u1 S.memH1_u2 S.norm_sq_u1 S.norm_sq_u2
      S.orth_u1_u2 S.weak_eigen_u1 S.weak_eigen_u2 S.rayleigh_lam3 hlam1_le he hc1, ?_⟩
    have hb2 := S.yang_m2_single_axis S.memH1_u2 S.memH1_u1 S.norm_sq_u2 S.norm_sq_u1
      horth21 S.weak_eigen_u2 S.weak_eigen_u1 hrr_swap S.lam2_le_lam3 he hc2
    rwa [hcomm] at hb2
  obtain ⟨h1x, h2x⟩ := axis_pair (1, 0, 0) (by norm_num [euclidDot3])
  obtain ⟨h1y, h2y⟩ := axis_pair (0, 1, 0) (by norm_num [euclidDot3])
  obtain ⟨h1z, h2z⟩ := axis_pair (0, 0, 1) (by norm_num [euclidDot3])
  have hgrad1 :
      (∫ p : Space3, (euclidDot3 (1, 0, 0) (S.du1 p)) ^ 2) +
      (∫ p : Space3, (euclidDot3 (0, 1, 0) (S.du1 p)) ^ 2) +
      (∫ p : Space3, (euclidDot3 (0, 0, 1) (S.du1 p)) ^ 2) = S.lam1 := by
    have ix := S.memH1_u1.integrable_dirDeriv_sq (1, 0, 0)
    have iy := S.memH1_u1.integrable_dirDeriv_sq (0, 1, 0)
    have iz := S.memH1_u1.integrable_dirDeriv_sq (0, 0, 1)
    rw [← integral3_add_fn ix iy, ← integral3_add_fn (integrable3_add_fn ix iy) iz,
      ← S.energy_u1]
    congr 1; ext p; unfold euclidDot3; ring
  have hgrad2 :
      (∫ p : Space3, (euclidDot3 (1, 0, 0) (S.du2 p)) ^ 2) +
      (∫ p : Space3, (euclidDot3 (0, 1, 0) (S.du2 p)) ^ 2) +
      (∫ p : Space3, (euclidDot3 (0, 0, 1) (S.du2 p)) ^ 2) = S.lam2 := by
    have ix := S.memH1_u2.integrable_dirDeriv_sq (1, 0, 0)
    have iy := S.memH1_u2.integrable_dirDeriv_sq (0, 1, 0)
    have iz := S.memH1_u2.integrable_dirDeriv_sq (0, 0, 1)
    rw [← integral3_add_fn ix iy, ← integral3_add_fn (integrable3_add_fn ix iy) iz,
      ← S.energy_u2]
    congr 1; ext p; unfold euclidDot3; ring
  set B : ℝ :=
    (∫ p : Space3, euclidDot3 (1, 0, 0) p * (S.u1 p * S.u2 p)) ^ 2 +
    (∫ p : Space3, euclidDot3 (0, 1, 0) p * (S.u1 p * S.u2 p)) ^ 2 +
    (∫ p : Space3, euclidDot3 (0, 0, 1) p * (S.u1 p * S.u2 p)) ^ 2
  have hsum1 :
      (S.lam3 - S.lam1) * (3 + (S.lam1 - S.lam2) * B) ≤
        4 * S.lam1 - (S.lam1 - S.lam2) ^ 2 * B := by
    dsimp only [B]; linarith [h1x, h1y, h1z, hgrad1]
  have hsum2 :
      (S.lam3 - S.lam2) * (3 + (S.lam2 - S.lam1) * B) ≤
        4 * S.lam2 - (S.lam2 - S.lam1) ^ 2 * B := by
    dsimp only [B]; linarith [h2x, h2y, h2z, hgrad2]
  have hw1 := mul_le_mul_of_nonneg_left hsum1 (sub_nonneg.mpr hlam1_le)
  have hw2 := mul_le_mul_of_nonneg_left hsum2 (sub_nonneg.mpr S.lam2_le_lam3)
  nlinarith [hw1, hw2]

/-- Normalized ratio form of 3D Yang's $m = 2$ inequality:
`6 * y^2 - 10 * (1 + x) * y + 7 * (1 + x^2) ≤ 0`. -/
theorem yang3_ratio_quadratic_nonpos :
    let x := S.lam2 / S.lam1
    let y := S.lam3 / S.lam1
    6 * y ^ 2 - 10 * (1 + x) * y + 7 * (1 + x ^ 2) ≤ 0 := by
  intro x y
  have hpos : 0 < S.lam1 := S.lam1_pos
  have hpos2 : 0 < S.lam1 ^ 2 := sq_pos_of_pos hpos
  have hyang := S.yang_first_inequality_3d_m2
  have hident :
      (6 * y ^ 2 - 10 * (1 + x) * y + 7 * (1 + x ^ 2)) * S.lam1 ^ 2 =
        (S.lam3 - S.lam1) * (3 * S.lam3 - 7 * S.lam1) +
          (S.lam3 - S.lam2) * (3 * S.lam3 - 7 * S.lam2) := by
    dsimp only [x, y]; field_simp [hpos.ne']; ring
  nlinarith [hyang, hident, hpos2]

/-- Low-ratio 3D Yang bound: whenever `lam2 / lam1 ≤ 243 / 200` (`1.215`),
`lam3 / lam1 < 1283 / 500` (`2.566`). -/
theorem yang3_ratio_lt_of_le_start (hx_hi : S.lam2 / S.lam1 ≤ 243 / 200) :
    S.lam3 / S.lam1 < 1283 / 500 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hx_lo : 1 ≤ x := (one_le_div S.lam1_pos).mpr S.lam1_le_lam2
  have hq : 6 * y ^ 2 - 10 * (1 + x) * y + 7 * (1 + x ^ 2) ≤ 0 :=
    S.yang3_ratio_quadratic_nonpos
  by_contra hge
  push Not at hge
  set c : ℝ := 1283 / 500
  have hqc : 0 < 6 * c ^ 2 - 10 * (1 + x) * c + 7 * (1 + x ^ 2) := by
    have hexp :
        6 * c ^ 2 - 10 * (1 + x) * c + 7 * (1 + x ^ 2) =
          7 * (x - 243 / 200) ^ 2 + (173 / 20) * (243 / 200 - x) + 2811 / 1000000 := by
      dsimp only [c]; ring
    rw [hexp]; nlinarith [sq_nonneg (x - 243 / 200), hx_hi]
  have hdiff :
      6 * y ^ 2 - 10 * (1 + x) * y + 7 * (1 + x ^ 2) =
        (6 * c ^ 2 - 10 * (1 + x) * c + 7 * (1 + x ^ 2)) +
          (y - c) * (6 * (y + c) - 10 * (1 + x)) := by ring
  have hslope : 0 ≤ 6 * (y + c) - 10 * (1 + x) := by dsimp only [c] at hge ⊢; linarith
  nlinarith [hq, hqc, hdiff, mul_nonneg (sub_nonneg.mpr hge) hslope]

end DirichletFirst3Spectrum3D

/-! ### Weak first-four 3D Dirichlet spectrum and $m = 3$ Yang's first inequality -/

/-- Weak variational characterization of the first four Dirichlet Laplacian eigenvalues
`0 < lam1 ≤ lam2 ≤ lam3 ≤ lam4` and first three $L^2$-orthonormal eigenfunctions
`u1, u2, u3 ∈ H^1_0(Ω)` on a bounded open three-dimensional domain `Ω ⊂ ℝ³`. -/
structure DirichletFirst4Spectrum3D (Ω : Set Space3) extends DirichletFirst3Spectrum3D Ω where
  lam4 : ℝ
  lam3_le_lam4 : lam3 ≤ lam4
  u3 : Space3 → ℝ
  du3 : Space3 → Space3
  memH1_u3 : MemH1Zero3 Ω u3 du3
  norm_sq_u3 : ∫ p : Space3, (u3 p) ^ 2 = 1
  orth_u1_u3 : ∫ p : Space3, u1 p * u3 p = 0
  orth_u2_u3 : ∫ p : Space3, u2 p * u3 p = 0
  weak_eigen_u3 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
    MemH1Zero3 Ω φ dφ →
      ∫ p : Space3, euclidDot3 (du3 p) (dφ p) = lam3 * ∫ p : Space3, u3 p * φ p
  rayleigh_lam4 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
    MemH1Zero3 Ω φ dφ →
      (∫ p : Space3, φ p * u1 p = 0) →
      (∫ p : Space3, φ p * u2 p = 0) →
      (∫ p : Space3, φ p * u3 p = 0) →
      lam4 * ∫ p : Space3, (φ p) ^ 2 ≤ ∫ p : Space3, euclidDot3 (dφ p) (dφ p)

namespace DirichletFirst4Spectrum3D

variable {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)

lemma weak_eigen_u3' (φ : Space3 → ℝ) (dφ : Space3 → Space3) (hφ : MemH1Zero3 Ω φ dφ) :
    ∫ p : Space3, euclidDot3 (S.du3 p) (dφ p) = S.lam3 * ∫ p : Space3, S.u3 p * φ p :=
  S.weak_eigen_u3 φ dφ hφ

/-- Negating `(u2, du2) ↦ (-u2, -du2)` preserves `DirichletFirst4Spectrum3D Ω`. -/
def negSecond4 (S : DirichletFirst4Spectrum3D Ω) : DirichletFirst4Spectrum3D Ω where
  toDirichletFirst3Spectrum3D := S.toDirichletFirst3Spectrum3D.negSecond
  lam4 := S.lam4
  lam3_le_lam4 := S.lam3_le_lam4
  u3 := S.u3
  du3 := S.du3
  memH1_u3 := S.memH1_u3
  norm_sq_u3 := S.norm_sq_u3
  orth_u1_u3 := S.orth_u1_u3
  orth_u2_u3 := by
    change ∫ p : Space3, (-S.u2 p) * S.u3 p = 0
    have heq : (fun p : Space3 => (-S.u2 p) * S.u3 p) = fun p => -(S.u2 p * S.u3 p) := by
      ext p; ring
    rw [heq, integral_neg, S.orth_u2_u3, neg_zero]
  weak_eigen_u3 := S.weak_eigen_u3
  rayleigh_lam4 := fun φ dφ hφ h1 h2 h3 => by
    refine S.rayleigh_lam4 φ dφ hφ h1 ?_ h3
    change ∫ p : Space3, φ p * (-S.u2 p) = 0 at h2
    have heq : (fun p : Space3 => φ p * (-S.u2 p)) = fun p => -(φ p * S.u2 p) := by ext p; ring
    rw [heq, integral_neg] at h2; linarith

/-- Negating `(u3, du3) ↦ (-u3, -du3)` preserves `DirichletFirst4Spectrum3D Ω`. -/
def negThird4 (S : DirichletFirst4Spectrum3D Ω) : DirichletFirst4Spectrum3D Ω where
  toDirichletFirst3Spectrum3D := S.toDirichletFirst3Spectrum3D
  lam4 := S.lam4
  lam3_le_lam4 := S.lam3_le_lam4
  u3 := fun p => -S.u3 p
  du3 := fun p => neg3 (S.du3 p)
  memH1_u3 := S.memH1_u3.neg
  norm_sq_u3 := by simpa using S.norm_sq_u3
  orth_u1_u3 := by
    have heq : (fun p : Space3 => S.u1 p * (-S.u3 p)) = fun p => -(S.u1 p * S.u3 p) := by
      ext p; ring
    rw [heq, integral_neg, S.orth_u1_u3, neg_zero]
  orth_u2_u3 := by
    have heq : (fun p : Space3 => S.u2 p * (-S.u3 p)) = fun p => -(S.u2 p * S.u3 p) := by
      ext p; ring
    rw [heq, integral_neg, S.orth_u2_u3, neg_zero]
  weak_eigen_u3 := fun φ dφ hφ => by
    have heq1 : (fun p : Space3 => euclidDot3 (neg3 (S.du3 p)) (dφ p)) =
        fun p => -euclidDot3 (S.du3 p) (dφ p) := by ext p; unfold euclidDot3 neg3; ring
    have heq2 : (fun p : Space3 => (-S.u3 p) * φ p) = fun p => -(S.u3 p * φ p) := by ext p; ring
    rw [heq1, heq2, integral_neg, integral_neg, S.weak_eigen_u3' φ dφ hφ]; ring
  rayleigh_lam4 := fun φ dφ hφ h1 h2 h3 => by
    refine S.rayleigh_lam4 φ dφ hφ h1 h2 ?_
    have heq : (fun p : Space3 => φ p * (-S.u3 p)) = fun p => -(φ p * S.u3 p) := by ext p; ring
    rw [heq, integral_neg] at h3; linarith

lemma energy_u3 : ∫ p : Space3, euclidDot3 (S.du3 p) (S.du3 p) = S.lam3 := by
  have h := S.weak_eigen_u3' S.u3 S.du3 S.memH1_u3
  have hsq : (fun p : Space3 => S.u3 p * S.u3 p) = fun p => (S.u3 p) ^ 2 := by ext p; ring
  rw [hsq, S.norm_sq_u3, mul_one] at h; exact h

lemma energy_orth_u1_u3 : ∫ p : Space3, euclidDot3 (S.du1 p) (S.du3 p) = 0 := by
  rw [S.weak_eigen_u1 S.u3 S.du3 S.memH1_u3, S.orth_u1_u3, mul_zero]

lemma energy_orth_u2_u3 : ∫ p : Space3, euclidDot3 (S.du2 p) (S.du3 p) = 0 := by
  rw [S.weak_eigen_u2 S.u3 S.du3 S.memH1_u3, S.orth_u2_u3, mul_zero]

/-- 3-mode shifted Rayleigh–Ritz inequality (`τ ≤ lam4`):
`0 ≤ ∫ |∇φ|² - τ ∫ φ² + (τ - lam1) ⟨φ, u1⟩² + (τ - lam2) ⟨φ, u2⟩² + (τ - lam3) ⟨φ, u3⟩²`. -/
theorem rayleigh_lam4_general {φ : Space3 → ℝ} {dφ : Space3 → Space3}
    (hφ : MemH1Zero3 Ω φ dφ) {τ : ℝ} (hτ : τ ≤ S.lam4) :
    0 ≤ (∫ p : Space3, euclidDot3 (dφ p) (dφ p)) - τ * (∫ p : Space3, (φ p) ^ 2) +
      (τ - S.lam1) * (∫ p : Space3, φ p * S.u1 p) ^ 2 +
      (τ - S.lam2) * (∫ p : Space3, φ p * S.u2 p) ^ 2 +
      (τ - S.lam3) * (∫ p : Space3, φ p * S.u3 p) ^ 2 := by
  set a₁ : ℝ := ∫ p : Space3, φ p * S.u1 p
  set a₂ : ℝ := ∫ p : Space3, φ p * S.u2 p
  set a₃ : ℝ := ∫ p : Space3, φ p * S.u3 p
  let ψ₂ : Space3 → ℝ := fun p => (φ p - a₁ * S.u1 p) - a₂ * S.u2 p
  let dψ₂ : Space3 → Space3 :=
    fun p => sub3 (sub3 (dφ p) (smul3 a₁ (S.du1 p))) (smul3 a₂ (S.du2 p))
  have hψ₂ : MemH1Zero3 Ω ψ₂ dψ₂ :=
    (hφ.sub (S.memH1_u1.smul a₁)).sub (S.memH1_u2.smul a₂)
  let ψ : Space3 → ℝ := fun p => ψ₂ p - a₃ * S.u3 p
  let dψ : Space3 → Space3 := fun p => sub3 (dψ₂ p) (smul3 a₃ (S.du3 p))
  have hψ : MemH1Zero3 Ω ψ dψ := hψ₂.sub (S.memH1_u3.smul a₃)
  have horth21 : ∫ p : Space3, S.u2 p * S.u1 p = 0 := by
    have heq : (fun p : Space3 => S.u2 p * S.u1 p) = fun p => S.u1 p * S.u2 p := by ext p; ring
    rw [heq, S.orth_u1_u2]
  have horth31 : ∫ p : Space3, S.u3 p * S.u1 p = 0 := by
    have heq : (fun p : Space3 => S.u3 p * S.u1 p) = fun p => S.u1 p * S.u3 p := by ext p; ring
    rw [heq, S.orth_u1_u3]
  have horth32 : ∫ p : Space3, S.u3 p * S.u2 p = 0 := by
    have heq : (fun p : Space3 => S.u3 p * S.u2 p) = fun p => S.u2 p * S.u3 p := by ext p; ring
    rw [heq, S.orth_u2_u3]
  have hψ₂1 : ∫ p : Space3, ψ₂ p * S.u1 p = 0 := by
    have heq : (fun p : Space3 => ψ₂ p * S.u1 p) =
        fun p => (φ p * S.u1 p - a₁ * (S.u1 p) ^ 2) - a₂ * (S.u2 p * S.u1 p) := by
      ext p; dsimp only [ψ₂]; ring
    rw [heq, integral3_sub_fn
      (integrable3_sub_fn (hφ.integrable_mul S.memH1_u1) (S.memH1_u1.integrable_sq.const_mul a₁))
      ((S.memH1_u2.integrable_mul S.memH1_u1).const_mul a₂),
      integral3_sub_fn (hφ.integrable_mul S.memH1_u1) (S.memH1_u1.integrable_sq.const_mul a₁),
      integral_const_mul, integral_const_mul, S.norm_sq_u1, horth21]
    dsimp only [a₁]; ring
  have hψ₂2 : ∫ p : Space3, ψ₂ p * S.u2 p = 0 := by
    have heq : (fun p : Space3 => ψ₂ p * S.u2 p) =
        fun p => (φ p * S.u2 p - a₁ * (S.u1 p * S.u2 p)) - a₂ * (S.u2 p) ^ 2 := by
      ext p; dsimp only [ψ₂]; ring
    rw [heq, integral3_sub_fn
      (integrable3_sub_fn (hφ.integrable_mul S.memH1_u2)
        ((S.memH1_u1.integrable_mul S.memH1_u2).const_mul a₁))
      (S.memH1_u2.integrable_sq.const_mul a₂),
      integral3_sub_fn (hφ.integrable_mul S.memH1_u2)
        ((S.memH1_u1.integrable_mul S.memH1_u2).const_mul a₁),
      integral_const_mul, integral_const_mul, S.orth_u1_u2, S.norm_sq_u2]
    dsimp only [a₂]; ring
  have hψ₂3 : ∫ p : Space3, ψ₂ p * S.u3 p = a₃ := by
    have heq : (fun p : Space3 => ψ₂ p * S.u3 p) =
        fun p => (φ p * S.u3 p - a₁ * (S.u1 p * S.u3 p)) - a₂ * (S.u2 p * S.u3 p) := by
      ext p; dsimp only [ψ₂]; ring
    rw [heq, integral3_sub_fn
      (integrable3_sub_fn (hφ.integrable_mul S.memH1_u3)
        ((S.memH1_u1.integrable_mul S.memH1_u3).const_mul a₁))
      ((S.memH1_u2.integrable_mul S.memH1_u3).const_mul a₂),
      integral3_sub_fn (hφ.integrable_mul S.memH1_u3)
        ((S.memH1_u1.integrable_mul S.memH1_u3).const_mul a₁),
      integral_const_mul, integral_const_mul, S.orth_u1_u3, S.orth_u2_u3]
    dsimp only [a₃]; ring
  have hψ1 : ∫ p : Space3, ψ p * S.u1 p = 0 := by
    have heq : (fun p : Space3 => ψ p * S.u1 p) =
        fun p => ψ₂ p * S.u1 p - a₃ * (S.u3 p * S.u1 p) := by ext p; dsimp only [ψ]; ring
    rw [heq, integral3_sub_fn (hψ₂.integrable_mul S.memH1_u1)
      ((S.memH1_u3.integrable_mul S.memH1_u1).const_mul a₃), integral_const_mul, hψ₂1, horth31]
    ring
  have hψ2 : ∫ p : Space3, ψ p * S.u2 p = 0 := by
    have heq : (fun p : Space3 => ψ p * S.u2 p) =
        fun p => ψ₂ p * S.u2 p - a₃ * (S.u3 p * S.u2 p) := by ext p; dsimp only [ψ]; ring
    rw [heq, integral3_sub_fn (hψ₂.integrable_mul S.memH1_u2)
      ((S.memH1_u3.integrable_mul S.memH1_u2).const_mul a₃), integral_const_mul, hψ₂2, horth32]
    ring
  have hψ3 : ∫ p : Space3, ψ p * S.u3 p = 0 := by
    have heq : (fun p : Space3 => ψ p * S.u3 p) =
        fun p => ψ₂ p * S.u3 p - a₃ * (S.u3 p) ^ 2 := by ext p; dsimp only [ψ]; ring
    rw [heq, integral3_sub_fn (hψ₂.integrable_mul S.memH1_u3)
      (S.memH1_u3.integrable_sq.const_mul a₃), integral_const_mul, hψ₂3, S.norm_sq_u3]
    ring
  have hτ_le := (mul_le_mul_of_nonneg_right hτ (integral_nonneg (fun _ => sq_nonneg _))).trans
    (S.rayleigh_lam4 ψ dψ hψ hψ1 hψ2 hψ3)
  have hnorm_ψ₂ :
      ∫ p : Space3, (ψ₂ p) ^ 2 = (∫ p : Space3, (φ p) ^ 2) - a₁ ^ 2 - a₂ ^ 2 := by
    have heq : (fun p : Space3 => (ψ₂ p) ^ 2) =
        fun p =>
          (((φ p) ^ 2 + a₁ ^ 2 * (S.u1 p) ^ 2) + a₂ ^ 2 * (S.u2 p) ^ 2) +
          ((-2 * a₁) * (φ p * S.u1 p) + (-2 * a₂) * (φ p * S.u2 p) +
            (2 * a₁ * a₂) * (S.u1 p * S.u2 p)) := by ext p; dsimp only [ψ₂]; ring
    have hiA := integrable3_add_fn
      (integrable3_add_fn hφ.integrable_sq (S.memH1_u1.integrable_sq.const_mul (a₁ ^ 2)))
      (S.memH1_u2.integrable_sq.const_mul (a₂ ^ 2))
    have hiB := integrable3_add_fn
      (integrable3_add_fn ((hφ.integrable_mul S.memH1_u1).const_mul (-2 * a₁))
        ((hφ.integrable_mul S.memH1_u2).const_mul (-2 * a₂)))
      ((S.memH1_u1.integrable_mul S.memH1_u2).const_mul (2 * a₁ * a₂))
    rw [heq, integral3_add_fn hiA hiB,
      integral3_add_fn (integrable3_add_fn hφ.integrable_sq (S.memH1_u1.integrable_sq.const_mul (a₁ ^ 2)))
        (S.memH1_u2.integrable_sq.const_mul (a₂ ^ 2)),
      integral3_add_fn hφ.integrable_sq (S.memH1_u1.integrable_sq.const_mul (a₁ ^ 2)),
      integral3_add_fn (integrable3_add_fn ((hφ.integrable_mul S.memH1_u1).const_mul (-2 * a₁))
        ((hφ.integrable_mul S.memH1_u2).const_mul (-2 * a₂)))
        ((S.memH1_u1.integrable_mul S.memH1_u2).const_mul (2 * a₁ * a₂)),
      integral3_add_fn ((hφ.integrable_mul S.memH1_u1).const_mul (-2 * a₁))
        ((hφ.integrable_mul S.memH1_u2).const_mul (-2 * a₂)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, S.norm_sq_u1, S.norm_sq_u2, S.orth_u1_u2]
    dsimp only [a₁, a₂]; ring
  have hnorm_ψ :
      ∫ p : Space3, (ψ p) ^ 2 = (∫ p : Space3, (φ p) ^ 2) - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 := by
    have heq : (fun p : Space3 => (ψ p) ^ 2) =
        fun p => ((ψ₂ p) ^ 2 + a₃ ^ 2 * (S.u3 p) ^ 2) - (2 * a₃) * (ψ₂ p * S.u3 p) := by
      ext p; dsimp only [ψ]; ring
    rw [heq, integral3_sub_fn
      (integrable3_add_fn hψ₂.integrable_sq (S.memH1_u3.integrable_sq.const_mul (a₃ ^ 2)))
      ((hψ₂.integrable_mul S.memH1_u3).const_mul (2 * a₃)),
      integral3_add_fn hψ₂.integrable_sq (S.memH1_u3.integrable_sq.const_mul (a₃ ^ 2)),
      integral_const_mul, integral_const_mul, hnorm_ψ₂, S.norm_sq_u3, hψ₂3]
    ring
  have hg1 : ∫ p : Space3, euclidDot3 (S.du1 p) (dφ p) = S.lam1 * a₁ := by
    rw [S.weak_eigen_u1 φ dφ hφ]
    have heq : (fun p : Space3 => S.u1 p * φ p) = fun p => φ p * S.u1 p := by ext p; ring
    rw [heq]
  have hg2 : ∫ p : Space3, euclidDot3 (S.du2 p) (dφ p) = S.lam2 * a₂ := by
    rw [S.weak_eigen_u2 φ dφ hφ]
    have heq : (fun p : Space3 => S.u2 p * φ p) = fun p => φ p * S.u2 p := by ext p; ring
    rw [heq]
  have hg3_ψ₂ : ∫ p : Space3, euclidDot3 (S.du3 p) (dψ₂ p) = S.lam3 * a₃ := by
    rw [S.weak_eigen_u3' ψ₂ dψ₂ hψ₂]
    have heq : (fun p : Space3 => S.u3 p * ψ₂ p) = fun p => ψ₂ p * S.u3 p := by ext p; ring
    rw [heq, hψ₂3]
  have henergy_ψ₂ :
      ∫ p : Space3, euclidDot3 (dψ₂ p) (dψ₂ p) =
        (∫ p : Space3, euclidDot3 (dφ p) (dφ p)) - S.lam1 * a₁ ^ 2 - S.lam2 * a₂ ^ 2 := by
    have heq : (fun p : Space3 => euclidDot3 (dψ₂ p) (dψ₂ p)) =
        fun p =>
          ((euclidDot3 (dφ p) (dφ p) + a₁ ^ 2 * euclidDot3 (S.du1 p) (S.du1 p)) +
            a₂ ^ 2 * euclidDot3 (S.du2 p) (S.du2 p)) +
          ((-2 * a₁) * euclidDot3 (S.du1 p) (dφ p) + (-2 * a₂) * euclidDot3 (S.du2 p) (dφ p) +
            (2 * a₁ * a₂) * euclidDot3 (S.du1 p) (S.du2 p)) := by
      ext p; dsimp only [dψ₂, sub3, smul3, euclidDot3]; ring
    have hi_g0 := hφ.integrable_grad_dot hφ
    have hi_g1 := S.memH1_u1.integrable_grad_dot S.memH1_u1
    have hi_g2 := S.memH1_u2.integrable_grad_dot S.memH1_u2
    have hi_g10 := S.memH1_u1.integrable_grad_dot hφ
    have hi_g20 := S.memH1_u2.integrable_grad_dot hφ
    have hi_g12 := S.memH1_u1.integrable_grad_dot S.memH1_u2
    have hiA := integrable3_add_fn
      (integrable3_add_fn hi_g0 (hi_g1.const_mul (a₁ ^ 2))) (hi_g2.const_mul (a₂ ^ 2))
    have hiB := integrable3_add_fn
      (integrable3_add_fn (hi_g10.const_mul (-2 * a₁)) (hi_g20.const_mul (-2 * a₂)))
      (hi_g12.const_mul (2 * a₁ * a₂))
    rw [heq, integral3_add_fn hiA hiB,
      integral3_add_fn (integrable3_add_fn hi_g0 (hi_g1.const_mul (a₁ ^ 2))) (hi_g2.const_mul (a₂ ^ 2)),
      integral3_add_fn hi_g0 (hi_g1.const_mul (a₁ ^ 2)),
      integral3_add_fn (integrable3_add_fn (hi_g10.const_mul (-2 * a₁)) (hi_g20.const_mul (-2 * a₂)))
        (hi_g12.const_mul (2 * a₁ * a₂)),
      integral3_add_fn (hi_g10.const_mul (-2 * a₁)) (hi_g20.const_mul (-2 * a₂)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, S.energy_u1, S.energy_u2, hg1, hg2, S.energy_orth_u1_u2]
    ring
  have henergy_ψ :
      ∫ p : Space3, euclidDot3 (dψ p) (dψ p) =
        (∫ p : Space3, euclidDot3 (dφ p) (dφ p)) -
          S.lam1 * a₁ ^ 2 - S.lam2 * a₂ ^ 2 - S.lam3 * a₃ ^ 2 := by
    have heq : (fun p : Space3 => euclidDot3 (dψ p) (dψ p)) =
        fun p => (euclidDot3 (dψ₂ p) (dψ₂ p) + a₃ ^ 2 * euclidDot3 (S.du3 p) (S.du3 p)) -
          (2 * a₃) * euclidDot3 (S.du3 p) (dψ₂ p) := by
      ext p; dsimp only [dψ, sub3, smul3, euclidDot3]; ring
    rw [heq, integral3_sub_fn
      (integrable3_add_fn (hψ₂.integrable_grad_dot hψ₂)
        ((S.memH1_u3.integrable_grad_dot S.memH1_u3).const_mul (a₃ ^ 2)))
      ((S.memH1_u3.integrable_grad_dot hψ₂).const_mul (2 * a₃)),
      integral3_add_fn (hψ₂.integrable_grad_dot hψ₂)
        ((S.memH1_u3.integrable_grad_dot S.memH1_u3).const_mul (a₃ ^ 2)),
      integral_const_mul, integral_const_mul, henergy_ψ₂, S.energy_u3, hg3_ψ₂]
    ring
  rw [hnorm_ψ, henergy_ψ] at hτ_le
  linarith

private lemma yang_m3_single_axis
    {u o1 o2 : Space3 → ℝ} {du do1 do2 : Space3 → Space3} {lam lam1' lam2' : ℝ}
    (hu : MemH1Zero3 Ω u du) (ho1 : MemH1Zero3 Ω o1 do1) (ho2 : MemH1Zero3 Ω o2 do2)
    (hnorm_u : ∫ p : Space3, (u p) ^ 2 = 1)
    (hnorm_o1 : ∫ p : Space3, (o1 p) ^ 2 = 1)
    (hnorm_o2 : ∫ p : Space3, (o2 p) ^ 2 = 1)
    (horth_uo1 : ∫ p : Space3, u p * o1 p = 0)
    (horth_uo2 : ∫ p : Space3, u p * o2 p = 0)
    (horth_o1o2 : ∫ p : Space3, o1 p * o2 p = 0)
    (heig_u : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
      MemH1Zero3 Ω φ dφ → ∫ p : Space3, euclidDot3 (du p) (dφ p) = lam * ∫ p : Space3, u p * φ p)
    (heig_o1 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
      MemH1Zero3 Ω φ dφ → ∫ p : Space3, euclidDot3 (do1 p) (dφ p) = lam1' * ∫ p : Space3, o1 p * φ p)
    (heig_o2 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
      MemH1Zero3 Ω φ dφ → ∫ p : Space3, euclidDot3 (do2 p) (dφ p) = lam2' * ∫ p : Space3, o2 p * φ p)
    (hrr : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
      MemH1Zero3 Ω φ dφ →
      (∫ p : Space3, φ p * u p = 0) →
      (∫ p : Space3, φ p * o1 p = 0) →
      (∫ p : Space3, φ p * o2 p = 0) →
      S.lam4 * ∫ p : Space3, (φ p) ^ 2 ≤ ∫ p : Space3, euclidDot3 (dφ p) (dφ p))
    (hlam_le : lam ≤ S.lam4)
    {e : Space3} (he_unit : euclidDot3 e e = 1) :
    (S.lam4 - lam) *
        (1 + (lam - lam1') * (∫ p : Space3, euclidDot3 e p * (u p * o1 p)) ^ 2 +
             (lam - lam2') * (∫ p : Space3, euclidDot3 e p * (u p * o2 p)) ^ 2) ≤
      4 * (∫ p : Space3, (euclidDot3 e (du p)) ^ 2) -
        (lam - lam1') ^ 2 * (∫ p : Space3, euclidDot3 e p * (u p * o1 p)) ^ 2 -
        (lam - lam2') ^ 2 * (∫ p : Space3, euclidDot3 e p * (u p * o2 p)) ^ 2 := by
  let a : Space3 → ℝ := fun p => euclidDot3 e p - 0
  have hau := hu.affine_mul S.isBounded_domain e 0
  set b₀ : ℝ := ∫ p : Space3, (a p * u p) * u p
  set b₁ : ℝ := ∫ p : Space3, euclidDot3 e p * (u p * o1 p)
  set b₂ : ℝ := ∫ p : Space3, euclidDot3 e p * (u p * o2 p)
  have hb₁_au : ∫ p : Space3, (a p * u p) * o1 p = b₁ := by
    dsimp only [b₁, a]; congr 1; ext p; ring
  have hb₂_au : ∫ p : Space3, (a p * u p) * o2 p = b₂ := by
    dsimp only [b₂, a]; congr 1; ext p; ring
  have hc1 : ∫ p : Space3, o1 p * euclidDot3 e (du p) = ((lam - lam1') / 2) * b₁ := by
    have hm := DirichletFirst3Spectrum3D.mixed_eigenpair_dirDeriv_eq3 S.isBounded_domain
      hu ho1 heig_u heig_o1 e
    dsimp only [b₁]; linarith [hm.2]
  have hc2 : ∫ p : Space3, o2 p * euclidDot3 e (du p) = ((lam - lam2') / 2) * b₂ := by
    have hm := DirichletFirst3Spectrum3D.mixed_eigenpair_dirDeriv_eq3 S.isBounded_domain
      hu ho2 heig_u heig_o2 e
    dsimp only [b₂]; linarith [hm.2]
  let φ : Space3 → ℝ := fun p => ((a p * u p - b₀ * u p) - b₁ * o1 p) - b₂ * o2 p
  let dφ : Space3 → Space3 :=
    fun p => sub3 (sub3 (sub3 (add3 (smul3 (u p) e) (smul3 (a p) (du p))) (smul3 b₀ (du p)))
      (smul3 b₁ (do1 p))) (smul3 b₂ (do2 p))
  have hφ : MemH1Zero3 Ω φ dφ := ((hau.sub (hu.smul b₀)).sub (ho1.smul b₁)).sub (ho2.smul b₂)
  have horth_o1u : ∫ p : Space3, o1 p * u p = 0 := by
    have heq : (fun p : Space3 => o1 p * u p) = fun p => u p * o1 p := by ext p; ring
    rw [heq, horth_uo1]
  have horth_o2u : ∫ p : Space3, o2 p * u p = 0 := by
    have heq : (fun p : Space3 => o2 p * u p) = fun p => u p * o2 p := by ext p; ring
    rw [heq, horth_uo2]
  have horth_o2o1 : ∫ p : Space3, o2 p * o1 p = 0 := by
    have heq : (fun p : Space3 => o2 p * o1 p) = fun p => o1 p * o2 p := by ext p; ring
    rw [heq, horth_o1o2]
  have hφ_u : ∫ p : Space3, φ p * u p = 0 := by
    have heq : (fun p : Space3 => φ p * u p) =
        fun p => (((a p * u p) * u p - b₀ * (u p) ^ 2) - b₁ * (o1 p * u p)) -
          b₂ * (o2 p * u p) := by ext p; dsimp only [φ]; ring
    have hi0 := hau.integrable_mul hu
    have hi1 := ho1.integrable_mul hu
    have hi2 := ho2.integrable_mul hu
    rw [heq,
      integral3_sub_fn (integrable3_sub_fn (integrable3_sub_fn hi0 (hu.integrable_sq.const_mul b₀))
        (hi1.const_mul b₁)) (hi2.const_mul b₂),
      integral3_sub_fn (integrable3_sub_fn hi0 (hu.integrable_sq.const_mul b₀)) (hi1.const_mul b₁),
      integral3_sub_fn hi0 (hu.integrable_sq.const_mul b₀),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hnorm_u, horth_o1u, horth_o2u]
    dsimp only [b₀]; ring
  have hφ_o1 : ∫ p : Space3, φ p * o1 p = 0 := by
    have heq : (fun p : Space3 => φ p * o1 p) =
        fun p => (((a p * u p) * o1 p - b₀ * (u p * o1 p)) - b₁ * (o1 p) ^ 2) -
          b₂ * (o2 p * o1 p) := by ext p; dsimp only [φ]; ring
    have hi0 := hau.integrable_mul ho1
    have hi1 := hu.integrable_mul ho1
    have hi2 := ho2.integrable_mul ho1
    rw [heq,
      integral3_sub_fn (integrable3_sub_fn (integrable3_sub_fn hi0 (hi1.const_mul b₀))
        (ho1.integrable_sq.const_mul b₁)) (hi2.const_mul b₂),
      integral3_sub_fn (integrable3_sub_fn hi0 (hi1.const_mul b₀)) (ho1.integrable_sq.const_mul b₁),
      integral3_sub_fn hi0 (hi1.const_mul b₀),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hb₁_au, horth_uo1, hnorm_o1, horth_o2o1]; ring
  have hφ_o2 : ∫ p : Space3, φ p * o2 p = 0 := by
    have heq : (fun p : Space3 => φ p * o2 p) =
        fun p => (((a p * u p) * o2 p - b₀ * (u p * o2 p)) - b₁ * (o1 p * o2 p)) -
          b₂ * (o2 p) ^ 2 := by ext p; dsimp only [φ]; ring
    have hi0 := hau.integrable_mul ho2
    have hi1 := hu.integrable_mul ho2
    have hi2 := ho1.integrable_mul ho2
    rw [heq,
      integral3_sub_fn (integrable3_sub_fn (integrable3_sub_fn hi0 (hi1.const_mul b₀))
        (hi2.const_mul b₁)) (ho2.integrable_sq.const_mul b₂),
      integral3_sub_fn (integrable3_sub_fn hi0 (hi1.const_mul b₀)) (hi2.const_mul b₁),
      integral3_sub_fn hi0 (hi1.const_mul b₀),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hb₂_au, horth_uo2, horth_o1o2, hnorm_o2]; ring
  have hrr_φ := hrr φ dφ hφ hφ_u hφ_o1 hφ_o2
  have haφ := hφ.affine_mul S.isBounded_domain e 0
  have heig_aφ := heig_u _ _ haφ
  have heig_uφ : ∫ p : Space3, euclidDot3 (du p) (dφ p) = 0 := by
    rw [heig_u φ dφ hφ]
    have heq : (fun p : Space3 => u p * φ p) = fun p => φ p * u p := by ext p; ring
    rw [heq, hφ_u, mul_zero]
  have heig_o1φ : ∫ p : Space3, euclidDot3 (do1 p) (dφ p) = 0 := by
    rw [heig_o1 φ dφ hφ]
    have heq : (fun p : Space3 => o1 p * φ p) = fun p => φ p * o1 p := by ext p; ring
    rw [heq, hφ_o1, mul_zero]
  have heig_o2φ : ∫ p : Space3, euclidDot3 (do2 p) (dφ p) = 0 := by
    rw [heig_o2 φ dφ hφ]
    have heq : (fun p : Space3 => o2 p * φ p) = fun p => φ p * o2 p := by ext p; ring
    rw [heq, hφ_o2, mul_zero]
  have huφ_ibp :
      (∫ p : Space3, u p * euclidDot3 e (dφ p)) + (∫ p : Space3, φ p * euclidDot3 e (du p)) = 0 := by
    have h0 := (hu.mul_memW11Zero hφ).integral_dirDeriv_eq_zero e
    have heq :
        (fun p : Space3 => euclidDot3 e (add3 (smul3 (u p) (dφ p)) (smul3 (φ p) (du p)))) =
          fun p => u p * euclidDot3 e (dφ p) + φ p * euclidDot3 e (du p) := by
      ext p; unfold euclidDot3 add3 smul3; ring
    rw [heq, integral3_add_fn (hu.integrable_mul_dirDeriv hφ e) (hφ.integrable_mul_dirDeriv hu e)] at h0
    exact h0
  have hau_φ : ∫ p : Space3, u p * (a p * φ p) = ∫ p : Space3, (φ p) ^ 2 := by
    have heq : (fun p : Space3 => (φ p) ^ 2) =
        fun p => ((u p * (a p * φ p) - b₀ * (φ p * u p)) - b₁ * (φ p * o1 p)) -
          b₂ * (φ p * o2 p) := by ext p; dsimp only [φ]; ring
    have hi0 := hu.integrable_mul haφ
    have hi1 := hφ.integrable_mul hu
    have hi2 := hφ.integrable_mul ho1
    have hi3 := hφ.integrable_mul ho2
    rw [heq,
      integral3_sub_fn (integrable3_sub_fn (integrable3_sub_fn hi0 (hi1.const_mul b₀))
        (hi2.const_mul b₁)) (hi3.const_mul b₂),
      integral3_sub_fn (integrable3_sub_fn hi0 (hi1.const_mul b₀)) (hi2.const_mul b₁),
      integral3_sub_fn hi0 (hi1.const_mul b₀),
      integral_const_mul, integral_const_mul, integral_const_mul, hφ_u, hφ_o1, hφ_o2]; ring
  have henergy_φ :
      ∫ p : Space3, euclidDot3 (dφ p) (dφ p) =
        lam * (∫ p : Space3, (φ p) ^ 2) - 2 * (∫ p : Space3, φ p * euclidDot3 e (du p)) := by
    have h1 :
        ∫ p : Space3, euclidDot3 (dφ p) (dφ p) =
          ∫ p : Space3, euclidDot3 (add3 (smul3 (u p) e) (smul3 (a p) (du p))) (dφ p) := by
      have heq : (fun p : Space3 => euclidDot3 (dφ p) (dφ p)) =
          fun p =>
            ((euclidDot3 (add3 (smul3 (u p) e) (smul3 (a p) (du p))) (dφ p) -
              b₀ * euclidDot3 (du p) (dφ p)) - b₁ * euclidDot3 (do1 p) (dφ p)) -
              b₂ * euclidDot3 (do2 p) (dφ p) := by
        ext p; dsimp only [dφ, sub3, smul3, euclidDot3]; ring
      have hi0 := hau.integrable_grad_dot hφ
      have hi1 := hu.integrable_grad_dot hφ
      have hi2 := ho1.integrable_grad_dot hφ
      have hi3 := ho2.integrable_grad_dot hφ
      rw [heq,
        integral3_sub_fn (integrable3_sub_fn (integrable3_sub_fn hi0 (hi1.const_mul b₀))
          (hi2.const_mul b₁)) (hi3.const_mul b₂),
        integral3_sub_fn (integrable3_sub_fn hi0 (hi1.const_mul b₀)) (hi2.const_mul b₁),
        integral3_sub_fn hi0 (hi1.const_mul b₀),
        integral_const_mul, integral_const_mul, integral_const_mul,
        heig_uφ, heig_o1φ, heig_o2φ]; ring
    have h2 :
        (fun p : Space3 => euclidDot3 (add3 (smul3 (u p) e) (smul3 (a p) (du p))) (dφ p)) =
          fun p => (u p * euclidDot3 e (dφ p) - φ p * euclidDot3 e (du p)) +
            euclidDot3 (du p) (add3 (smul3 (φ p) e) (smul3 (a p) (dφ p))) := by
      ext p; dsimp only [euclidDot3, add3, smul3]; ring
    rw [h1, h2, integral3_add_fn
      (integrable3_sub_fn (hu.integrable_mul_dirDeriv hφ e) (hφ.integrable_mul_dirDeriv hu e))
      (hu.integrable_grad_dot haφ),
      integral3_sub_fn (hu.integrable_mul_dirDeriv hφ e) (hφ.integrable_mul_dirDeriv hu e),
      heig_aφ, hau_φ]
    linarith [huφ_ibp]
  have hu_du_zero : ∫ p : Space3, u p * euclidDot3 e (du p) = 0 := by
    have h0 := (hu.mul_memW11Zero hu).integral_dirDeriv_eq_zero e
    have heq :
        (fun p : Space3 => euclidDot3 e (add3 (smul3 (u p) (du p)) (smul3 (u p) (du p)))) =
          fun p => 2 * (u p * euclidDot3 e (du p)) := by ext p; unfold euclidDot3 add3 smul3; ring
    rw [heq, integral_const_mul] at h0; linarith
  have hau_du : ∫ p : Space3, (a p * u p) * euclidDot3 e (du p) = -(1 / 2 : ℝ) := by
    obtain ⟨_, hibp⟩ :=
      (hu.mul_memW11Zero hu).integral_affine_mul_dirDeriv S.isBounded_domain e 0 e
    have hsq : (fun p : Space3 => u p * u p) = fun p => (u p) ^ 2 := by ext p; ring
    rw [he_unit, hsq, hnorm_u, mul_one] at hibp
    have heq :
        (fun p : Space3 => (euclidDot3 e p - 0) *
          euclidDot3 e (add3 (smul3 (u p) (du p)) (smul3 (u p) (du p)))) =
          fun p => 2 * ((a p * u p) * euclidDot3 e (du p)) := by
      ext p; dsimp only [a, euclidDot3, add3, smul3]; ring
    rw [heq, integral_const_mul] at hibp; linarith
  have hphi_du :
      -2 * (∫ p : Space3, φ p * euclidDot3 e (du p)) =
        1 + (lam - lam1') * b₁ ^ 2 + (lam - lam2') * b₂ ^ 2 := by
    have heq : (fun p : Space3 => φ p * euclidDot3 e (du p)) =
        fun p => (((a p * u p) * euclidDot3 e (du p) - b₀ * (u p * euclidDot3 e (du p))) -
          b₁ * (o1 p * euclidDot3 e (du p))) - b₂ * (o2 p * euclidDot3 e (du p)) := by
      ext p; dsimp only [φ]; ring
    have hi0 := hau.integrable_mul_dirDeriv hu e
    have hi1 := hu.integrable_mul_dirDeriv hu e
    have hi2 := ho1.integrable_mul_dirDeriv hu e
    have hi3 := ho2.integrable_mul_dirDeriv hu e
    rw [heq,
      integral3_sub_fn (integrable3_sub_fn (integrable3_sub_fn hi0 (hi1.const_mul b₀))
        (hi2.const_mul b₁)) (hi3.const_mul b₂),
      integral3_sub_fn (integrable3_sub_fn hi0 (hi1.const_mul b₀)) (hi2.const_mul b₁),
      integral3_sub_fn hi0 (hi1.const_mul b₀),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hau_du, hu_du_zero, hc1, hc2]; ring
  set c₁ : ℝ := ((lam - lam1') / 2) * b₁
  set c₂ : ℝ := ((lam - lam2') / 2) * b₂
  let ψ : Space3 → ℝ := fun p => (euclidDot3 e (du p) - c₁ * o1 p) - c₂ * o2 p
  have hdu_asm := hu.aestronglyMeasurable_dirDeriv e
  have hdu_sq := hu.integrable_dirDeriv_sq e
  have hi_o1du := ho1.integrable_mul_dirDeriv hu e
  have hi_o2du := ho2.integrable_mul_dirDeriv hu e
  have hi_o1o2 := ho1.integrable_mul ho2
  have hnorm_ψ :
      ∫ p : Space3, (ψ p) ^ 2 =
        (∫ p : Space3, (euclidDot3 e (du p)) ^ 2) - c₁ ^ 2 - c₂ ^ 2 := by
    have heq : (fun p : Space3 => (ψ p) ^ 2) =
        fun p =>
          (((euclidDot3 e (du p)) ^ 2 + c₁ ^ 2 * (o1 p) ^ 2) + c₂ ^ 2 * (o2 p) ^ 2) +
          ((-2 * c₁) * (o1 p * euclidDot3 e (du p)) + (-2 * c₂) * (o2 p * euclidDot3 e (du p)) +
            (2 * c₁ * c₂) * (o1 p * o2 p)) := by ext p; dsimp only [ψ]; ring
    have hiA := integrable3_add_fn
      (integrable3_add_fn hdu_sq (ho1.integrable_sq.const_mul (c₁ ^ 2)))
      (ho2.integrable_sq.const_mul (c₂ ^ 2))
    have hiB := integrable3_add_fn
      (integrable3_add_fn (hi_o1du.const_mul (-2 * c₁)) (hi_o2du.const_mul (-2 * c₂)))
      (hi_o1o2.const_mul (2 * c₁ * c₂))
    rw [heq, integral3_add_fn hiA hiB,
      integral3_add_fn (integrable3_add_fn hdu_sq (ho1.integrable_sq.const_mul (c₁ ^ 2)))
        (ho2.integrable_sq.const_mul (c₂ ^ 2)),
      integral3_add_fn hdu_sq (ho1.integrable_sq.const_mul (c₁ ^ 2)),
      integral3_add_fn (integrable3_add_fn (hi_o1du.const_mul (-2 * c₁)) (hi_o2du.const_mul (-2 * c₂)))
        (hi_o1o2.const_mul (2 * c₁ * c₂)),
      integral3_add_fn (hi_o1du.const_mul (-2 * c₁)) (hi_o2du.const_mul (-2 * c₂)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hnorm_o1, hnorm_o2, hc1, hc2, horth_o1o2]
    dsimp only [c₁, c₂]; ring
  have hφ_ψ : ∫ p : Space3, φ p * ψ p = ∫ p : Space3, φ p * euclidDot3 e (du p) := by
    have heq : (fun p : Space3 => φ p * ψ p) =
        fun p => (φ p * euclidDot3 e (du p) - c₁ * (φ p * o1 p)) - c₂ * (φ p * o2 p) := by
      ext p; dsimp only [ψ]; ring
    rw [heq, integral3_sub_fn
      (integrable3_sub_fn (hφ.integrable_mul_dirDeriv hu e) ((hφ.integrable_mul ho1).const_mul c₁))
      ((hφ.integrable_mul ho2).const_mul c₂),
      integral3_sub_fn (hφ.integrable_mul_dirDeriv hu e) ((hφ.integrable_mul ho1).const_mul c₁),
      integral_const_mul, integral_const_mul, hφ_o1, hφ_o2]; ring
  set δ : ℝ := S.lam4 - lam
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hlam_le
  have hsq_nn : 0 ≤ ∫ p : Space3, ((δ / 2) * φ p + ψ p) ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hψ_sq_int : Integrable (fun p => (ψ p) ^ 2) := by
    have heq : (fun p : Space3 => (ψ p) ^ 2) =
        fun p =>
          (((euclidDot3 e (du p)) ^ 2 + c₁ ^ 2 * (o1 p) ^ 2) + c₂ ^ 2 * (o2 p) ^ 2) +
          ((-2 * c₁) * (o1 p * euclidDot3 e (du p)) + (-2 * c₂) * (o2 p * euclidDot3 e (du p)) +
            (2 * c₁ * c₂) * (o1 p * o2 p)) := by ext p; dsimp only [ψ]; ring
    rw [heq]
    exact (integrable3_add_fn
      (integrable3_add_fn hdu_sq (ho1.integrable_sq.const_mul (c₁ ^ 2)))
      (ho2.integrable_sq.const_mul (c₂ ^ 2))).add
      (integrable3_add_fn
        (integrable3_add_fn (hi_o1du.const_mul (-2 * c₁)) (hi_o2du.const_mul (-2 * c₂)))
        (hi_o1o2.const_mul (2 * c₁ * c₂)))
  have hψ_asm : AEStronglyMeasurable ψ volume :=
    ((hdu_asm.sub (ho1.aestronglyMeasurable_val.const_mul c₁)).sub
      (ho2.aestronglyMeasurable_val.const_mul c₂)).congr (ae_of_all _ (fun _ => rfl))
  have hi_φψ : Integrable (fun p => φ p * ψ p) :=
    integrable3_mul_of_integrable_sq hφ.aestronglyMeasurable_val hψ_asm hφ.integrable_sq hψ_sq_int
  have hexp : (fun p : Space3 => ((δ / 2) * φ p + ψ p) ^ 2) =
      fun p => ((δ ^ 2 / 4) * (φ p) ^ 2 + δ * (φ p * ψ p)) + (ψ p) ^ 2 := by ext p; ring
  rw [hexp,
    integral3_add_fn (integrable3_add_fn (hφ.integrable_sq.const_mul (δ ^ 2 / 4))
      (hi_φψ.const_mul δ)) hψ_sq_int,
    integral3_add_fn (hφ.integrable_sq.const_mul (δ ^ 2 / 4)) (hi_φψ.const_mul δ),
    integral_const_mul, integral_const_mul, hφ_ψ, hnorm_ψ] at hsq_nn
  have hkey1 : δ * ∫ p : Space3, (φ p) ^ 2 ≤ -2 * ∫ p : Space3, φ p * euclidDot3 e (du p) := by
    dsimp only [δ]; linarith [hrr_φ, henergy_φ]
  have hmul_key := mul_le_mul_of_nonneg_left hkey1 hδ_nn
  have hmul_rhs :
      δ * (-2 * ∫ p : Space3, φ p * euclidDot3 e (du p)) =
        δ * (1 + (lam - lam1') * b₁ ^ 2 + (lam - lam2') * b₂ ^ 2) := by
    rw [hphi_du]
  have hphi_du_mul :
      δ * (∫ p : Space3, φ p * euclidDot3 e (du p)) =
        -(1 / 2) * (δ * (1 + (lam - lam1') * b₁ ^ 2 + (lam - lam2') * b₂ ^ 2)) := by
    linear_combination -(1 / 2) * hmul_rhs
  have hc_sq :
      c₁ ^ 2 + c₂ ^ 2 =
        (1 / 4) * ((lam - lam1') ^ 2 * b₁ ^ 2 + (lam - lam2') ^ 2 * b₂ ^ 2) := by
    dsimp only [c₁, c₂]; ring
  have hcomb :
      (S.lam4 - lam) * (1 + (lam - lam1') * b₁ ^ 2 + (lam - lam2') * b₂ ^ 2) ≤
        4 * (∫ p : Space3, (euclidDot3 e (du p)) ^ 2) -
          (lam - lam1') ^ 2 * b₁ ^ 2 - (lam - lam2') ^ 2 * b₂ ^ 2 := by
    change δ * _ ≤ _
    have hδ_assoc : δ ^ 2 / 4 * (∫ p : Space3, (φ p) ^ 2) =
        (1 / 4) * (δ * (δ * ∫ p : Space3, (φ p) ^ 2)) := by ring
    linarith [hsq_nn, hmul_key, hmul_rhs, hphi_du_mul, hc_sq, hδ_assoc]
  exact hcomb

/-- **Yang's First Inequality in 3D ($n = 3, m = 3$)** proved from first principles:
`∑_{i=1}^3 (lam4 - lam_i) * (3 * lam4 - 7 * lam_i) ≤ 0`. -/
theorem yang_first_inequality_3d_m3 :
    (S.lam4 - S.lam1) * (3 * S.lam4 - 7 * S.lam1) +
      (S.lam4 - S.lam2) * (3 * S.lam4 - 7 * S.lam2) +
      (S.lam4 - S.lam3) * (3 * S.lam4 - 7 * S.lam3) ≤ 0 := by
  have horth21 : ∫ p : Space3, S.u2 p * S.u1 p = 0 := by
    have heq : (fun p : Space3 => S.u2 p * S.u1 p) = fun p => S.u1 p * S.u2 p := by ext p; ring
    rw [heq, S.orth_u1_u2]
  have horth31 : ∫ p : Space3, S.u3 p * S.u1 p = 0 := by
    have heq : (fun p : Space3 => S.u3 p * S.u1 p) = fun p => S.u1 p * S.u3 p := by ext p; ring
    rw [heq, S.orth_u1_u3]
  have horth32 : ∫ p : Space3, S.u3 p * S.u2 p = 0 := by
    have heq : (fun p : Space3 => S.u3 p * S.u2 p) = fun p => S.u2 p * S.u3 p := by ext p; ring
    rw [heq, S.orth_u2_u3]
  have hlam1_le : S.lam1 ≤ S.lam4 := (S.lam1_le_lam2.trans S.lam2_le_lam3).trans S.lam3_le_lam4
  have hlam2_le : S.lam2 ≤ S.lam4 := S.lam2_le_lam3.trans S.lam3_le_lam4
  have axis_triple (e : Space3) (he : euclidDot3 e e = 1) :
      let b12 := (∫ p : Space3, euclidDot3 e p * (S.u1 p * S.u2 p)) ^ 2
      let b13 := (∫ p : Space3, euclidDot3 e p * (S.u1 p * S.u3 p)) ^ 2
      let b23 := (∫ p : Space3, euclidDot3 e p * (S.u2 p * S.u3 p)) ^ 2
      ((S.lam4 - S.lam1) * (1 + (S.lam1 - S.lam2) * b12 + (S.lam1 - S.lam3) * b13) ≤
        4 * (∫ p : Space3, (euclidDot3 e (S.du1 p)) ^ 2) -
          (S.lam1 - S.lam2) ^ 2 * b12 - (S.lam1 - S.lam3) ^ 2 * b13) ∧
      ((S.lam4 - S.lam2) * (1 + (S.lam2 - S.lam1) * b12 + (S.lam2 - S.lam3) * b23) ≤
        4 * (∫ p : Space3, (euclidDot3 e (S.du2 p)) ^ 2) -
          (S.lam2 - S.lam1) ^ 2 * b12 - (S.lam2 - S.lam3) ^ 2 * b23) ∧
      ((S.lam4 - S.lam3) * (1 + (S.lam3 - S.lam1) * b13 + (S.lam3 - S.lam2) * b23) ≤
        4 * (∫ p : Space3, (euclidDot3 e (S.du3 p)) ^ 2) -
          (S.lam3 - S.lam1) ^ 2 * b13 - (S.lam3 - S.lam2) ^ 2 * b23) := by
    have hc21 : ∫ p : Space3, euclidDot3 e p * (S.u2 p * S.u1 p) =
        ∫ p : Space3, euclidDot3 e p * (S.u1 p * S.u2 p) := by congr 1; ext p; ring
    have hc31 : ∫ p : Space3, euclidDot3 e p * (S.u3 p * S.u1 p) =
        ∫ p : Space3, euclidDot3 e p * (S.u1 p * S.u3 p) := by congr 1; ext p; ring
    have hc32 : ∫ p : Space3, euclidDot3 e p * (S.u3 p * S.u2 p) =
        ∫ p : Space3, euclidDot3 e p * (S.u2 p * S.u3 p) := by congr 1; ext p; ring
    have hb1 := S.yang_m3_single_axis S.memH1_u1 S.memH1_u2 S.memH1_u3
      S.norm_sq_u1 S.norm_sq_u2 S.norm_sq_u3 S.orth_u1_u2 S.orth_u1_u3 S.orth_u2_u3
      S.weak_eigen_u1 S.weak_eigen_u2 S.weak_eigen_u3' S.rayleigh_lam4 hlam1_le he
    have hb2 := S.yang_m3_single_axis S.memH1_u2 S.memH1_u1 S.memH1_u3
      S.norm_sq_u2 S.norm_sq_u1 S.norm_sq_u3 horth21 S.orth_u2_u3 S.orth_u1_u3
      S.weak_eigen_u2 S.weak_eigen_u1 S.weak_eigen_u3'
      (fun φ dφ hφ h2 h1 h3 => S.rayleigh_lam4 φ dφ hφ h1 h2 h3) hlam2_le he
    have hb3 := S.yang_m3_single_axis S.memH1_u3 S.memH1_u1 S.memH1_u2
      S.norm_sq_u3 S.norm_sq_u1 S.norm_sq_u2 horth31 horth32 S.orth_u1_u2
      S.weak_eigen_u3' S.weak_eigen_u1 S.weak_eigen_u2
      (fun φ dφ hφ h3 h1 h2 => S.rayleigh_lam4 φ dφ hφ h1 h2 h3) S.lam3_le_lam4 he
    rw [hc21] at hb2
    rw [hc31, hc32] at hb3
    exact ⟨hb1, hb2, hb3⟩
  obtain ⟨h1x, h2x, h3x⟩ := axis_triple (1, 0, 0) (by norm_num [euclidDot3])
  obtain ⟨h1y, h2y, h3y⟩ := axis_triple (0, 1, 0) (by norm_num [euclidDot3])
  obtain ⟨h1z, h2z, h3z⟩ := axis_triple (0, 0, 1) (by norm_num [euclidDot3])
  have hgrad {u : Space3 → ℝ} {du : Space3 → Space3} {lam : ℝ}
      (hu : MemH1Zero3 Ω u du) (hen : ∫ p : Space3, euclidDot3 (du p) (du p) = lam) :
      (∫ p : Space3, (euclidDot3 (1, 0, 0) (du p)) ^ 2) +
      (∫ p : Space3, (euclidDot3 (0, 1, 0) (du p)) ^ 2) +
      (∫ p : Space3, (euclidDot3 (0, 0, 1) (du p)) ^ 2) = lam := by
    have ix := hu.integrable_dirDeriv_sq (1, 0, 0)
    have iy := hu.integrable_dirDeriv_sq (0, 1, 0)
    have iz := hu.integrable_dirDeriv_sq (0, 0, 1)
    rw [← integral3_add_fn ix iy, ← integral3_add_fn (integrable3_add_fn ix iy) iz, ← hen]
    congr 1; ext p; unfold euclidDot3; ring
  have hg1 := hgrad S.memH1_u1 S.energy_u1
  have hg2 := hgrad S.memH1_u2 S.energy_u2
  have hg3 := hgrad S.memH1_u3 S.energy_u3
  set B12 : ℝ :=
    (∫ p : Space3, euclidDot3 (1, 0, 0) p * (S.u1 p * S.u2 p)) ^ 2 +
    (∫ p : Space3, euclidDot3 (0, 1, 0) p * (S.u1 p * S.u2 p)) ^ 2 +
    (∫ p : Space3, euclidDot3 (0, 0, 1) p * (S.u1 p * S.u2 p)) ^ 2
  set B13 : ℝ :=
    (∫ p : Space3, euclidDot3 (1, 0, 0) p * (S.u1 p * S.u3 p)) ^ 2 +
    (∫ p : Space3, euclidDot3 (0, 1, 0) p * (S.u1 p * S.u3 p)) ^ 2 +
    (∫ p : Space3, euclidDot3 (0, 0, 1) p * (S.u1 p * S.u3 p)) ^ 2
  set B23 : ℝ :=
    (∫ p : Space3, euclidDot3 (1, 0, 0) p * (S.u2 p * S.u3 p)) ^ 2 +
    (∫ p : Space3, euclidDot3 (0, 1, 0) p * (S.u2 p * S.u3 p)) ^ 2 +
    (∫ p : Space3, euclidDot3 (0, 0, 1) p * (S.u2 p * S.u3 p)) ^ 2
  have hs1 :
      (S.lam4 - S.lam1) * (3 + (S.lam1 - S.lam2) * B12 + (S.lam1 - S.lam3) * B13) ≤
        4 * S.lam1 - (S.lam1 - S.lam2) ^ 2 * B12 - (S.lam1 - S.lam3) ^ 2 * B13 := by
    dsimp only [B12, B13]; linarith [h1x, h1y, h1z, hg1]
  have hs2 :
      (S.lam4 - S.lam2) * (3 + (S.lam2 - S.lam1) * B12 + (S.lam2 - S.lam3) * B23) ≤
        4 * S.lam2 - (S.lam2 - S.lam1) ^ 2 * B12 - (S.lam2 - S.lam3) ^ 2 * B23 := by
    dsimp only [B12, B23]; linarith [h2x, h2y, h2z, hg2]
  have hs3 :
      (S.lam4 - S.lam3) * (3 + (S.lam3 - S.lam1) * B13 + (S.lam3 - S.lam2) * B23) ≤
        4 * S.lam3 - (S.lam3 - S.lam1) ^ 2 * B13 - (S.lam3 - S.lam2) ^ 2 * B23 := by
    dsimp only [B13, B23]; linarith [h3x, h3y, h3z, hg3]
  have hw1 := mul_le_mul_of_nonneg_left hs1 (sub_nonneg.mpr hlam1_le)
  have hw2 := mul_le_mul_of_nonneg_left hs2 (sub_nonneg.mpr hlam2_le)
  have hw3 := mul_le_mul_of_nonneg_left hs3 (sub_nonneg.mpr S.lam3_le_lam4)
  have hcancel :
      (S.lam4 - S.lam1) * (3 * S.lam4 - 7 * S.lam1) +
        (S.lam4 - S.lam2) * (3 * S.lam4 - 7 * S.lam2) +
        (S.lam4 - S.lam3) * (3 * S.lam4 - 7 * S.lam3) =
      ((S.lam4 - S.lam1) *
          ((S.lam4 - S.lam1) * (3 + (S.lam1 - S.lam2) * B12 + (S.lam1 - S.lam3) * B13)) -
        (S.lam4 - S.lam1) *
          (4 * S.lam1 - (S.lam1 - S.lam2) ^ 2 * B12 - (S.lam1 - S.lam3) ^ 2 * B13)) +
      ((S.lam4 - S.lam2) *
          ((S.lam4 - S.lam2) * (3 + (S.lam2 - S.lam1) * B12 + (S.lam2 - S.lam3) * B23)) -
        (S.lam4 - S.lam2) *
          (4 * S.lam2 - (S.lam2 - S.lam1) ^ 2 * B12 - (S.lam2 - S.lam3) ^ 2 * B23)) +
      ((S.lam4 - S.lam3) *
          ((S.lam4 - S.lam3) * (3 + (S.lam3 - S.lam1) * B13 + (S.lam3 - S.lam2) * B23)) -
        (S.lam4 - S.lam3) *
          (4 * S.lam3 - (S.lam3 - S.lam1) ^ 2 * B13 - (S.lam3 - S.lam2) ^ 2 * B23)) := by
    ring
  linarith [hw1, hw2, hw3, hcancel]

/-- Normalized ratio form of 3D Yang's $m = 3$ inequality:
`9 * w^2 - 10 * (1 + x + y) * w + 7 * (1 + x^2 + y^2) ≤ 0`. -/
theorem yang4_ratio_quadratic_nonpos :
    let x := S.lam2 / S.lam1
    let y := S.lam3 / S.lam1
    let w := S.lam4 / S.lam1
    9 * w ^ 2 - 10 * (1 + x + y) * w + 7 * (1 + x ^ 2 + y ^ 2) ≤ 0 := by
  intro x y w
  have hpos : 0 < S.lam1 := S.lam1_pos
  have hpos2 : 0 < S.lam1 ^ 2 := sq_pos_of_pos hpos
  have hyang := S.yang_first_inequality_3d_m3
  have hident :
      (9 * w ^ 2 - 10 * (1 + x + y) * w + 7 * (1 + x ^ 2 + y ^ 2)) * S.lam1 ^ 2 =
        (S.lam4 - S.lam1) * (3 * S.lam4 - 7 * S.lam1) +
          (S.lam4 - S.lam2) * (3 * S.lam4 - 7 * S.lam2) +
          (S.lam4 - S.lam3) * (3 * S.lam4 - 7 * S.lam3) := by
    dsimp only [x, y, w]; field_simp [hpos.ne']; ring
  nlinarith [hyang, hident, hpos2]

/-- Square-root-free elimination lemma for `lam4 / lam1`: if `W` lies to the right of the
Yang $m = 3$ vertex (`5 * (1 + x + y) ≤ 9 * W`) and makes the Yang quadratic strictly positive,
then `lam4 / lam1 < W`. -/
theorem yang4_ratio_lt_of_quadratic_pos {W : ℝ}
    (hvert : 5 * (1 + S.lam2 / S.lam1 + S.lam3 / S.lam1) ≤ 9 * W)
    (hqpos : 0 < 9 * W ^ 2 - 10 * (1 + S.lam2 / S.lam1 + S.lam3 / S.lam1) * W +
      7 * (1 + (S.lam2 / S.lam1) ^ 2 + (S.lam3 / S.lam1) ^ 2)) :
    S.lam4 / S.lam1 < W := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  set w : ℝ := S.lam4 / S.lam1
  have hq : 9 * w ^ 2 - 10 * (1 + x + y) * w + 7 * (1 + x ^ 2 + y ^ 2) ≤ 0 :=
    S.yang4_ratio_quadratic_nonpos
  by_contra hge
  push Not at hge
  have hdiff :
      9 * w ^ 2 - 10 * (1 + x + y) * w + 7 * (1 + x ^ 2 + y ^ 2) =
        (9 * W ^ 2 - 10 * (1 + x + y) * W + 7 * (1 + x ^ 2 + y ^ 2)) +
          (w - W) * (9 * (w + W) - 10 * (1 + x + y)) := by ring
  have hslope : 0 ≤ 9 * (w + W) - 10 * (1 + x + y) := by linarith
  nlinarith [hq, hqpos, hdiff, mul_nonneg (sub_nonneg.mpr hge) hslope]

/-- Low-ratio 3D Yang $m = 3$ corollary: whenever `lam2 / lam1 ≤ 123 / 100` (`1.23`) and
`lam3 / lam1 ≤ 1283 / 500` (`2.566`), we have `lam4 / lam1 < 323 / 100` (`3.23`) and
`(lam2 + lam3 + lam4) / lam1 < 167 / 25` (`6.68`). -/
theorem yang4_bounds_le_123_div_100
    (hx_hi : S.lam2 / S.lam1 ≤ 123 / 100)
    (hy_hi : S.lam3 / S.lam1 ≤ 1283 / 500) :
    S.lam4 / S.lam1 < 323 / 100 ∧
    (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hw_lt : S.lam4 / S.lam1 < 323 / 100 := by
    refine S.yang4_ratio_lt_of_quadratic_pos (by linarith) ?_
    have hident :
        9 * (323 / 100 : ℝ) ^ 2 - 10 * (1 + x + y) * (323 / 100) + 7 * (1 + x ^ 2 + y ^ 2) =
          7 * (y - 323 / 140) ^ 2 + 7 * (123 / 100 - x) ^ 2 +
            (377 / 25) * (123 / 100 - x) + 153793 / 70000 := by ring
    rw [hident]
    nlinarith [sq_nonneg (y - 323 / 140), sq_nonneg (123 / 100 - x), hx_hi]
  have hsum_lt : S.lam4 / S.lam1 < 167 / 25 - x - y := by
    refine S.yang4_ratio_lt_of_quadratic_pos (by linarith) ?_
    have hident :
        9 * (167 / 25 - x - y) ^ 2 - 10 * (1 + x + y) * (167 / 25 - x - y) +
          7 * (1 + x ^ 2 + y ^ 2) =
          26 * (y - 2213 / 650 + (19 / 26) * x) ^ 2 +
            (315 / 26) * (123 / 100 - x) ^ 2 +
            (23219 / 1300) * (123 / 100 - x) + 33003 / 260000 := by ring
    rw [hident]
    nlinarith [sq_nonneg (y - 2213 / 650 + (19 / 26) * x), sq_nonneg (123 / 100 - x), hx_hi]
  refine ⟨hw_lt, ?_⟩
  have hdiv : (S.lam2 + S.lam3 + S.lam4) / S.lam1 = x + y + S.lam4 / S.lam1 := by
    dsimp only [x, y]; ring
  linarith

end DirichletFirst4Spectrum3D

end

end TruthMines.ThreeDimDirichletEigenvalueRatios
