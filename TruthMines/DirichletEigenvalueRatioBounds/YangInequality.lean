import TruthMines.DirichletEigenvalueRatioBounds.SobolevCalculus

/-!
# Weak Planar Dirichlet Spectrum and First-Principles Proof of Yang's First Inequality

This module defines `DirichletFirstThreeSpectrum Ω` on a bounded open domain `Ω ⊂ ℝ²` from our
concrete $H^1_0(\Omega)$ Sobolev closure `MemH1Zero Ω`, derives the general two-mode shifted
Rayleigh–Ritz inequality (`lem:rr`(b)), and proves **Yang's first inequality** (`n = m = 2`,
Yang 1991 / Ashbaugh 1999 (3.31))

$$(\lambda_3 - \lambda_1)(\lambda_3 - 3\lambda_1) +
  (\lambda_3 - \lambda_2)(\lambda_3 - 3\lambda_2) \le 0$$

entirely from first principles via the projected coordinate trial functions
$\varphi_{i,a} = a u_i - \langle a u_i, u_1 \rangle u_1 - \langle a u_i, u_2 \rangle u_2 \in H^1_0(\Omega)$,
eliminating Yang 1991 as an external assumption. From this it establishes Lemma 5.4 (`lem:yang`):
whenever $\lambda_2 / \lambda_1 \le 189 / 125 = 1.512$,
$$\frac{\lambda_3}{\lambda_1} < \frac{368713}{100000} < \frac{3775663}{1024000}
  \quad\text{and}\quad
  \frac{\lambda_2 + \lambda_3}{\lambda_1} < \frac{519913}{100000} < \frac{5400747}{1024000}.$$
-/

set_option autoImplicit false

open MeasureTheory

namespace TruthMines.DirichletEigenvalueRatioBounds

noncomputable section

lemma integrable_add_fn {f g : Plane → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p => f p + g p) := hf.add hg

lemma integrable_sub_fn {f g : Plane → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p => f p - g p) := hf.sub hg

lemma integral_add_fn {f g : Plane → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ p : Plane, (f p + g p)) = (∫ p : Plane, f p) + (∫ p : Plane, g p) := integral_add hf hg

lemma integral_sub_fn {f g : Plane → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ p : Plane, (f p - g p)) = (∫ p : Plane, f p) - (∫ p : Plane, g p) := integral_sub hf hg

lemma MemH1Zero.integrable_mul_dirDeriv {Ω : Set Plane} {u w : Plane → ℝ} {du dw : Plane → Plane}
    (hu : MemH1Zero Ω u du) (hw : MemH1Zero Ω w dw) (e : Plane) :
    Integrable (fun p => u p * euclidDot e (dw p)) := by
  have h1 : Integrable (fun p => e.1 * (u p * (dw p).1)) :=
    (integrable_mul_of_integrable_sq hu.aestronglyMeasurable_val hw.aestronglyMeasurable_grad_fst
      hu.integrable_sq hw.integrable_grad_fst_sq).const_mul e.1
  have h2 : Integrable (fun p => e.2 * (u p * (dw p).2)) :=
    (integrable_mul_of_integrable_sq hu.aestronglyMeasurable_val hw.aestronglyMeasurable_grad_snd
      hu.integrable_sq hw.integrable_grad_snd_sq).const_mul e.2
  exact (integrable_add_fn h1 h2).congr (ae_of_all _ (fun p => by dsimp only [euclidDot]; ring))

/-- Weak variational characterization of the first three Dirichlet Laplacian eigenvalues
`0 < lam1 ≤ lam2 ≤ lam3` and first two $L^2$-orthonormal eigenfunctions `u1, u2 ∈ H^1_0(Ω)` on a
bounded open planar domain `Ω ⊂ ℝ²`, with `u1 ≥ 0` bounded in $L^\infty(\Omega)$
(`main.tex`, Lemmas 2.1 and 2.2(a)). -/
structure DirichletFirstThreeSpectrum (Ω : Set Plane) where
  isOpen_domain : IsOpen Ω
  isBounded_domain : Bornology.IsBounded Ω
  lam1 : ℝ
  lam2 : ℝ
  lam3 : ℝ
  lam1_pos : 0 < lam1
  lam1_le_lam2 : lam1 ≤ lam2
  lam2_le_lam3 : lam2 ≤ lam3
  u1 : Plane → ℝ
  du1 : Plane → Plane
  u2 : Plane → ℝ
  du2 : Plane → Plane
  memH1_u1 : MemH1Zero Ω u1 du1
  memH1_u2 : MemH1Zero Ω u2 du2
  u1_nonneg : ∀ p, 0 ≤ u1 p
  u1_upper : ℝ
  u1_upper_nonneg : 0 ≤ u1_upper
  u1_le_upper : ∀ p, u1 p ≤ u1_upper
  norm_sq_u1 : ∫ p : Plane, (u1 p) ^ 2 = 1
  norm_sq_u2 : ∫ p : Plane, (u2 p) ^ 2 = 1
  orth_u1_u2 : ∫ p : Plane, u1 p * u2 p = 0
  weak_eigen_u1 : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
    MemH1Zero Ω φ dφ →
      ∫ p : Plane, euclidDot (du1 p) (dφ p) = lam1 * ∫ p : Plane, u1 p * φ p
  weak_eigen_u2 : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
    MemH1Zero Ω φ dφ →
      ∫ p : Plane, euclidDot (du2 p) (dφ p) = lam2 * ∫ p : Plane, u2 p * φ p
  rayleigh_lam3 : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
    MemH1Zero Ω φ dφ →
      (∫ p : Plane, φ p * u1 p = 0) →
      (∫ p : Plane, φ p * u2 p = 0) →
      lam3 * ∫ p : Plane, (φ p) ^ 2 ≤ ∫ p : Plane, euclidDot (dφ p) (dφ p)

namespace DirichletFirstThreeSpectrum

variable {Ω : Set Plane} (S : DirichletFirstThreeSpectrum Ω)

/-- Negating the second eigenfunction `(u2, du2) ↦ (-u2, -du2)` preserves the spectral structure. -/
def negSecond (S : DirichletFirstThreeSpectrum Ω) : DirichletFirstThreeSpectrum Ω where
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
  du2 := fun p => (-(S.du2 p).1, -(S.du2 p).2)
  memH1_u1 := S.memH1_u1
  memH1_u2 := S.memH1_u2.neg
  u1_nonneg := S.u1_nonneg
  u1_upper := S.u1_upper
  u1_upper_nonneg := S.u1_upper_nonneg
  u1_le_upper := S.u1_le_upper
  norm_sq_u1 := S.norm_sq_u1
  norm_sq_u2 := by simpa using S.norm_sq_u2
  orth_u1_u2 := by
    have heq : (fun p : Plane => S.u1 p * (-S.u2 p)) = fun p => -(S.u1 p * S.u2 p) := by
      ext p; ring
    rw [heq, integral_neg, S.orth_u1_u2, neg_zero]
  weak_eigen_u1 := S.weak_eigen_u1
  weak_eigen_u2 := fun φ dφ hφ => by
    have heq1 :
        (fun p : Plane => euclidDot (-(S.du2 p).1, -(S.du2 p).2) (dφ p)) =
          fun p => -euclidDot (S.du2 p) (dφ p) := by
      ext p; unfold euclidDot; ring
    have heq2 : (fun p : Plane => (-S.u2 p) * φ p) = fun p => -(S.u2 p * φ p) := by
      ext p; ring
    rw [heq1, heq2, integral_neg, integral_neg, S.weak_eigen_u2 φ dφ hφ]
    ring
  rayleigh_lam3 := fun φ dφ hφ h1 h2 => by
    refine S.rayleigh_lam3 φ dφ hφ h1 ?_
    have heq : (fun p : Plane => φ p * (-S.u2 p)) = fun p => -(φ p * S.u2 p) := by
      ext p; ring
    rw [heq, integral_neg] at h2
    linarith

lemma energy_u1 : ∫ p : Plane, euclidDot (S.du1 p) (S.du1 p) = S.lam1 := by
  have h := S.weak_eigen_u1 S.u1 S.du1 S.memH1_u1
  have hsq : (fun p : Plane => S.u1 p * S.u1 p) = fun p => (S.u1 p) ^ 2 := by ext p; ring
  rw [hsq, S.norm_sq_u1, mul_one] at h
  exact h

lemma energy_u2 : ∫ p : Plane, euclidDot (S.du2 p) (S.du2 p) = S.lam2 := by
  have h := S.weak_eigen_u2 S.u2 S.du2 S.memH1_u2
  have hsq : (fun p : Plane => S.u2 p * S.u2 p) = fun p => (S.u2 p) ^ 2 := by ext p; ring
  rw [hsq, S.norm_sq_u2, mul_one] at h
  exact h

lemma energy_orth_u1_u2 : ∫ p : Plane, euclidDot (S.du1 p) (S.du2 p) = 0 := by
  rw [S.weak_eigen_u1 S.u2 S.du2 S.memH1_u2, S.orth_u1_u2, mul_zero]

/-- Lemma 2.2(b) (`lem:rr`(b)): for every `φ ∈ H^1_0(Ω)` and every `τ ≤ lam3`,
`∫ |∇φ|² - τ ∫ φ² + (τ - lam1) ⟨φ, u1⟩² + (τ - lam2) ⟨φ, u2⟩² ≥ 0`. -/
theorem rayleigh_lam3_general {φ : Plane → ℝ} {dφ : Plane → Plane}
    (hφ : MemH1Zero Ω φ dφ) {τ : ℝ} (hτ : τ ≤ S.lam3) :
    0 ≤ (∫ p : Plane, euclidDot (dφ p) (dφ p)) - τ * (∫ p : Plane, (φ p) ^ 2) +
      (τ - S.lam1) * (∫ p : Plane, φ p * S.u1 p) ^ 2 +
      (τ - S.lam2) * (∫ p : Plane, φ p * S.u2 p) ^ 2 := by
  set a₁ : ℝ := ∫ p : Plane, φ p * S.u1 p
  set a₂ : ℝ := ∫ p : Plane, φ p * S.u2 p
  let ψ : Plane → ℝ := fun p => (φ p - a₁ * S.u1 p) - a₂ * S.u2 p
  let dψ : Plane → Plane :=
    fun p => (((dφ p).1 - a₁ * (S.du1 p).1) - a₂ * (S.du2 p).1,
      ((dφ p).2 - a₁ * (S.du1 p).2) - a₂ * (S.du2 p).2)
  have hψ : MemH1Zero Ω ψ dψ :=
    (hφ.sub (S.memH1_u1.smul a₁)).sub (S.memH1_u2.smul a₂)
  have hi_φ1 : Integrable (fun p => φ p * S.u1 p) := hφ.integrable_mul S.memH1_u1
  have hi_φ2 : Integrable (fun p => φ p * S.u2 p) := hφ.integrable_mul S.memH1_u2
  have hi_12 : Integrable (fun p => S.u1 p * S.u2 p) := S.memH1_u1.integrable_mul S.memH1_u2
  have hi_21 : Integrable (fun p => S.u2 p * S.u1 p) := S.memH1_u2.integrable_mul S.memH1_u1
  have horth21 : ∫ p : Plane, S.u2 p * S.u1 p = 0 := by
    have heq : (fun p : Plane => S.u2 p * S.u1 p) = fun p => S.u1 p * S.u2 p := by ext p; ring
    rw [heq, S.orth_u1_u2]
  have hψ1 : ∫ p : Plane, ψ p * S.u1 p = 0 := by
    have heq :
        (fun p : Plane => ψ p * S.u1 p) =
          fun p => (φ p * S.u1 p - a₁ * (S.u1 p) ^ 2) - a₂ * (S.u2 p * S.u1 p) := by
      ext p; dsimp only [ψ]; ring
    rw [heq, integral_sub_fn (integrable_sub_fn hi_φ1 (S.memH1_u1.integrable_sq.const_mul a₁)) (hi_21.const_mul a₂),
      integral_sub_fn hi_φ1 (S.memH1_u1.integrable_sq.const_mul a₁),
      integral_const_mul, integral_const_mul, S.norm_sq_u1, horth21]
    dsimp only [a₁]
    ring
  have hψ2 : ∫ p : Plane, ψ p * S.u2 p = 0 := by
    have heq :
        (fun p : Plane => ψ p * S.u2 p) =
          fun p => (φ p * S.u2 p - a₁ * (S.u1 p * S.u2 p)) - a₂ * (S.u2 p) ^ 2 := by
      ext p; dsimp only [ψ]; ring
    rw [heq, integral_sub_fn (integrable_sub_fn hi_φ2 (hi_12.const_mul a₁)) (S.memH1_u2.integrable_sq.const_mul a₂),
      integral_sub_fn hi_φ2 (hi_12.const_mul a₁),
      integral_const_mul, integral_const_mul, S.orth_u1_u2, S.norm_sq_u2]
    dsimp only [a₂]
    ring
  have hrr := S.rayleigh_lam3 ψ dψ hψ hψ1 hψ2
  have hτ_le : τ * ∫ p : Plane, (ψ p) ^ 2 ≤ ∫ p : Plane, euclidDot (dψ p) (dψ p) :=
    (mul_le_mul_of_nonneg_right hτ (integral_nonneg (fun _ => sq_nonneg _))).trans hrr
  have hnorm_ψ :
      ∫ p : Plane, (ψ p) ^ 2 = (∫ p : Plane, (φ p) ^ 2) - a₁ ^ 2 - a₂ ^ 2 := by
    have heq :
        (fun p : Plane => (ψ p) ^ 2) =
          fun p =>
            (((φ p) ^ 2 + a₁ ^ 2 * (S.u1 p) ^ 2) + a₂ ^ 2 * (S.u2 p) ^ 2) +
              ((-2 * a₁) * (φ p * S.u1 p) + (-2 * a₂) * (φ p * S.u2 p) +
                (2 * a₁ * a₂) * (S.u1 p * S.u2 p)) := by
      ext p; dsimp only [ψ]; ring
    have hiA := integrable_add_fn
      (integrable_add_fn hφ.integrable_sq (S.memH1_u1.integrable_sq.const_mul (a₁ ^ 2)))
      (S.memH1_u2.integrable_sq.const_mul (a₂ ^ 2))
    have hiB := integrable_add_fn
      (integrable_add_fn (hi_φ1.const_mul (-2 * a₁)) (hi_φ2.const_mul (-2 * a₂)))
      (hi_12.const_mul (2 * a₁ * a₂))
    rw [heq, integral_add_fn hiA hiB,
      integral_add_fn (integrable_add_fn hφ.integrable_sq (S.memH1_u1.integrable_sq.const_mul (a₁ ^ 2)))
        (S.memH1_u2.integrable_sq.const_mul (a₂ ^ 2)),
      integral_add_fn hφ.integrable_sq (S.memH1_u1.integrable_sq.const_mul (a₁ ^ 2)),
      integral_add_fn (integrable_add_fn (hi_φ1.const_mul (-2 * a₁)) (hi_φ2.const_mul (-2 * a₂)))
        (hi_12.const_mul (2 * a₁ * a₂)),
      integral_add_fn (hi_φ1.const_mul (-2 * a₁)) (hi_φ2.const_mul (-2 * a₂)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, S.norm_sq_u1, S.norm_sq_u2, S.orth_u1_u2]
    dsimp only [a₁, a₂]
    ring
  have hg_φ1 : ∫ p : Plane, euclidDot (S.du1 p) (dφ p) = S.lam1 * a₁ := by
    rw [S.weak_eigen_u1 φ dφ hφ]
    have heq : (fun p : Plane => S.u1 p * φ p) = fun p => φ p * S.u1 p := by ext p; ring
    rw [heq]
  have hg_φ2 : ∫ p : Plane, euclidDot (S.du2 p) (dφ p) = S.lam2 * a₂ := by
    rw [S.weak_eigen_u2 φ dφ hφ]
    have heq : (fun p : Plane => S.u2 p * φ p) = fun p => φ p * S.u2 p := by ext p; ring
    rw [heq]
  have henergy_ψ :
      ∫ p : Plane, euclidDot (dψ p) (dψ p) =
        (∫ p : Plane, euclidDot (dφ p) (dφ p)) - S.lam1 * a₁ ^ 2 - S.lam2 * a₂ ^ 2 := by
    have heq :
        (fun p : Plane => euclidDot (dψ p) (dψ p)) =
          fun p =>
            ((euclidDot (dφ p) (dφ p) + a₁ ^ 2 * euclidDot (S.du1 p) (S.du1 p)) +
              a₂ ^ 2 * euclidDot (S.du2 p) (S.du2 p)) +
            ((-2 * a₁) * euclidDot (S.du1 p) (dφ p) + (-2 * a₂) * euclidDot (S.du2 p) (dφ p) +
              (2 * a₁ * a₂) * euclidDot (S.du1 p) (S.du2 p)) := by
      ext p; dsimp only [dψ, euclidDot]; ring
    have hi_g0 := hφ.integrable_grad_dot hφ
    have hi_g1 := S.memH1_u1.integrable_grad_dot S.memH1_u1
    have hi_g2 := S.memH1_u2.integrable_grad_dot S.memH1_u2
    have hi_g10 := S.memH1_u1.integrable_grad_dot hφ
    have hi_g20 := S.memH1_u2.integrable_grad_dot hφ
    have hi_g12 := S.memH1_u1.integrable_grad_dot S.memH1_u2
    have hiA := integrable_add_fn
      (integrable_add_fn hi_g0 (hi_g1.const_mul (a₁ ^ 2))) (hi_g2.const_mul (a₂ ^ 2))
    have hiB := integrable_add_fn
      (integrable_add_fn (hi_g10.const_mul (-2 * a₁)) (hi_g20.const_mul (-2 * a₂)))
      (hi_g12.const_mul (2 * a₁ * a₂))
    rw [heq, integral_add_fn hiA hiB,
      integral_add_fn (integrable_add_fn hi_g0 (hi_g1.const_mul (a₁ ^ 2))) (hi_g2.const_mul (a₂ ^ 2)),
      integral_add_fn hi_g0 (hi_g1.const_mul (a₁ ^ 2)),
      integral_add_fn (integrable_add_fn (hi_g10.const_mul (-2 * a₁)) (hi_g20.const_mul (-2 * a₂)))
        (hi_g12.const_mul (2 * a₁ * a₂)),
      integral_add_fn (hi_g10.const_mul (-2 * a₁)) (hi_g20.const_mul (-2 * a₂)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, S.energy_u1, S.energy_u2, hg_φ1, hg_φ2, S.energy_orth_u1_u2]
    ring
  rw [hnorm_ψ, henergy_ψ] at hτ_le
  linarith

/-! ### First-principles derivation of Yang's first inequality (`n = m = 2`) -/

/-- Mixed directional derivative skew-symmetry (`prop:gram`(i) unnormalized):
`∫ u1 ⟨e, du2⟩ = ((lam2 - lam1) / 2) * ∫ ⟨e, p⟩ u1 u2` and
`∫ u2 ⟨e, du1⟩ = -((lam2 - lam1) / 2) * ∫ ⟨e, p⟩ u1 u2`. -/
theorem mixed_eigen_dirDeriv_eq (e : Plane) :
    (∫ p : Plane, S.u1 p * euclidDot e (S.du2 p) =
      ((S.lam2 - S.lam1) / 2) * ∫ p : Plane, euclidDot e p * (S.u1 p * S.u2 p)) ∧
    (∫ p : Plane, S.u2 p * euclidDot e (S.du1 p) =
      -((S.lam2 - S.lam1) / 2) * ∫ p : Plane, euclidDot e p * (S.u1 p * S.u2 p)) := by
  let a : Plane → ℝ := fun p => euclidDot e p - 0
  have ha1 : MemH1Zero Ω (fun p => a p * S.u1 p)
      (fun p => (e.1 * S.u1 p + a p * (S.du1 p).1, e.2 * S.u1 p + a p * (S.du1 p).2)) :=
    S.memH1_u1.affine_mul S.isBounded_domain e 0
  have ha2 : MemH1Zero Ω (fun p => a p * S.u2 p)
      (fun p => (e.1 * S.u2 p + a p * (S.du2 p).1, e.2 * S.u2 p + a p * (S.du2 p).2)) :=
    S.memH1_u2.affine_mul S.isBounded_domain e 0
  have hw2 := S.weak_eigen_u2 _ _ ha1
  have hw1 := S.weak_eigen_u1 _ _ ha2
  have hsub_ibp :
      (∫ p : Plane, S.u1 p * euclidDot e (S.du2 p)) +
        (∫ p : Plane, S.u2 p * euclidDot e (S.du1 p)) = 0 := by
    have hw11 := S.memH1_u1.mul_memW11Zero S.memH1_u2
    have h0 := hw11.integral_dirDeriv_eq_zero e
    have hi1 : Integrable (fun p => S.u1 p * euclidDot e (S.du2 p)) := S.memH1_u1.integrable_mul_dirDeriv S.memH1_u2 e
    have hi2 : Integrable (fun p => S.u2 p * euclidDot e (S.du1 p)) := S.memH1_u2.integrable_mul_dirDeriv S.memH1_u1 e
    have heq :
        (fun p : Plane =>
          euclidDot e (S.u1 p * (S.du2 p).1 + S.u2 p * (S.du1 p).1,
            S.u1 p * (S.du2 p).2 + S.u2 p * (S.du1 p).2)) =
          fun p => S.u1 p * euclidDot e (S.du2 p) + S.u2 p * euclidDot e (S.du1 p) := by
      ext p; unfold euclidDot; ring
    rw [heq, integral_add_fn hi1 hi2] at h0
    exact h0
  have hdiff :
      (∫ p : Plane, S.u1 p * euclidDot e (S.du2 p)) -
        (∫ p : Plane, S.u2 p * euclidDot e (S.du1 p)) =
        (S.lam2 - S.lam1) * ∫ p : Plane, euclidDot e p * (S.u1 p * S.u2 p) := by
    have hi1 : Integrable (fun p => S.u1 p * euclidDot e (S.du2 p)) := S.memH1_u1.integrable_mul_dirDeriv S.memH1_u2 e
    have hi2 : Integrable (fun p => S.u2 p * euclidDot e (S.du1 p)) := S.memH1_u2.integrable_mul_dirDeriv S.memH1_u1 e
    have hi_mid : Integrable (fun p => euclidDot e p * euclidDot (S.du1 p) (S.du2 p)) := by
      have h1 := ha1.integrable_grad_dot S.memH1_u2
      have heq :
          (fun p : Plane => euclidDot e p * euclidDot (S.du1 p) (S.du2 p)) =
            fun p =>
              euclidDot (e.1 * S.u1 p + a p * (S.du1 p).1, e.2 * S.u1 p + a p * (S.du1 p).2)
                (S.du2 p) - S.u1 p * euclidDot e (S.du2 p) := by
        ext p; dsimp only [a, euclidDot]; ring
      rw [heq]
      exact h1.sub hi1
    have hlhs2 :
        (fun p : Plane =>
          euclidDot (S.du2 p) (e.1 * S.u1 p + a p * (S.du1 p).1, e.2 * S.u1 p + a p * (S.du1 p).2)) =
          fun p => S.u1 p * euclidDot e (S.du2 p) + euclidDot e p * euclidDot (S.du1 p) (S.du2 p) := by
      ext p; dsimp only [a, euclidDot]; ring
    have hlhs1 :
        (fun p : Plane =>
          euclidDot (S.du1 p) (e.1 * S.u2 p + a p * (S.du2 p).1, e.2 * S.u2 p + a p * (S.du2 p).2)) =
          fun p => S.u2 p * euclidDot e (S.du1 p) + euclidDot e p * euclidDot (S.du1 p) (S.du2 p) := by
      ext p; dsimp only [a, euclidDot]; ring
    have hrhs2 :
        (fun p : Plane => S.u2 p * (a p * S.u1 p)) =
          fun p => euclidDot e p * (S.u1 p * S.u2 p) := by
      ext p; dsimp only [a]; ring
    have hrhs1 :
        (fun p : Plane => S.u1 p * (a p * S.u2 p)) =
          fun p => euclidDot e p * (S.u1 p * S.u2 p) := by
      ext p; dsimp only [a]; ring
    rw [hlhs2, integral_add_fn hi1 hi_mid, hrhs2] at hw2
    rw [hlhs1, integral_add_fn hi2 hi_mid, hrhs1] at hw1
    linarith
  constructor <;> linarith

/-- Per-mode, per-axis Yang variational bound along any unit direction `e ∈ ℝ²`:
for `i = 1` (`u = u1, lam = lam1, other = u2, lam' = lam2`) and symmetrically for `i = 2`. -/
private lemma yang_single_axis_bound
    {u other : Plane → ℝ} {du dother : Plane → Plane} {lam lam' : ℝ}
    (hu : MemH1Zero Ω u du) (ho : MemH1Zero Ω other dother)
    (hnorm_u : ∫ p : Plane, (u p) ^ 2 = 1)
    (hnorm_o : ∫ p : Plane, (other p) ^ 2 = 1)
    (horth : ∫ p : Plane, u p * other p = 0)
    (heig_u : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
      MemH1Zero Ω φ dφ → ∫ p : Plane, euclidDot (du p) (dφ p) = lam * ∫ p : Plane, u p * φ p)
    (heig_o : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
      MemH1Zero Ω φ dφ → ∫ p : Plane, euclidDot (dother p) (dφ p) = lam' * ∫ p : Plane, other p * φ p)
    (hrr : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
      MemH1Zero Ω φ dφ →
      (∫ p : Plane, φ p * u p = 0) →
      (∫ p : Plane, φ p * other p = 0) →
      S.lam3 * ∫ p : Plane, (φ p) ^ 2 ≤ ∫ p : Plane, euclidDot (dφ p) (dφ p))
    (hlam_le : lam ≤ S.lam3)
    {e : Plane} (he_unit : euclidDot e e = 1)
    (hc_cross : ∫ p : Plane, other p * euclidDot e (du p) =
      ((lam - lam') / 2) * ∫ p : Plane, euclidDot e p * (u p * other p)) :
    (S.lam3 - lam) *
        (1 + (lam - lam') * (∫ p : Plane, euclidDot e p * (u p * other p)) ^ 2) ≤
      4 * (∫ p : Plane, (euclidDot e (du p)) ^ 2) -
        (lam - lam') ^ 2 * (∫ p : Plane, euclidDot e p * (u p * other p)) ^ 2 := by
  let a : Plane → ℝ := fun p => euclidDot e p - 0
  have hau : MemH1Zero Ω (fun p => a p * u p)
      (fun p => (e.1 * u p + a p * (du p).1, e.2 * u p + a p * (du p).2)) :=
    hu.affine_mul S.isBounded_domain e 0
  set b₁ : ℝ := ∫ p : Plane, (a p * u p) * u p
  set b₂ : ℝ := ∫ p : Plane, (a p * u p) * other p
  have hb₂_eq : b₂ = ∫ p : Plane, euclidDot e p * (u p * other p) := by
    dsimp only [b₂, a]
    congr 1; ext p; ring
  let φ : Plane → ℝ := fun p => (a p * u p - b₁ * u p) - b₂ * other p
  let dφ : Plane → Plane :=
    fun p => (((e.1 * u p + a p * (du p).1) - b₁ * (du p).1) - b₂ * (dother p).1,
      ((e.2 * u p + a p * (du p).2) - b₁ * (du p).2) - b₂ * (dother p).2)
  have hφ : MemH1Zero Ω φ dφ := (hau.sub (hu.smul b₁)).sub (ho.smul b₂)
  have horth_ou : ∫ p : Plane, other p * u p = 0 := by
    have heq : (fun p : Plane => other p * u p) = fun p => u p * other p := by ext p; ring
    rw [heq, horth]
  have hφ_u : ∫ p : Plane, φ p * u p = 0 := by
    have heq : (fun p : Plane => φ p * u p) =
        fun p => ((a p * u p) * u p - b₁ * (u p) ^ 2) - b₂ * (other p * u p) := by
      ext p; dsimp only [φ]; ring
    have hi1 := hau.integrable_mul hu
    have hi2 := ho.integrable_mul hu
    rw [heq, integral_sub_fn (integrable_sub_fn hi1 (hu.integrable_sq.const_mul b₁)) (hi2.const_mul b₂),
      integral_sub_fn hi1 (hu.integrable_sq.const_mul b₁), integral_const_mul, integral_const_mul,
      hnorm_u, horth_ou]
    dsimp only [b₁]; ring
  have hφ_o : ∫ p : Plane, φ p * other p = 0 := by
    have heq : (fun p : Plane => φ p * other p) =
        fun p => ((a p * u p) * other p - b₁ * (u p * other p)) - b₂ * (other p) ^ 2 := by
      ext p; dsimp only [φ]; ring
    have hi1 := hau.integrable_mul ho
    have hi2 := hu.integrable_mul ho
    rw [heq, integral_sub_fn (integrable_sub_fn hi1 (hi2.const_mul b₁)) (ho.integrable_sq.const_mul b₂),
      integral_sub_fn hi1 (hi2.const_mul b₁), integral_const_mul, integral_const_mul,
      horth, hnorm_o]
    dsimp only [b₂]; ring
  -- Step 1: Rayleigh-Ritz on φ
  have hrr_φ := hrr φ dφ hφ hφ_u hφ_o
  -- Step 2: Energy of φ via testing heig_u on `a * φ ∈ H^1_0(Ω)`
  have haφ : MemH1Zero Ω (fun p => a p * φ p)
      (fun p => (e.1 * φ p + a p * (dφ p).1, e.2 * φ p + a p * (dφ p).2)) :=
    hφ.affine_mul S.isBounded_domain e 0
  have heig_aφ := heig_u _ _ haφ
  have heig_uφ : ∫ p : Plane, euclidDot (du p) (dφ p) = 0 := by
    rw [heig_u φ dφ hφ]
    have heq : (fun p : Plane => u p * φ p) = fun p => φ p * u p := by ext p; ring
    rw [heq, hφ_u, mul_zero]
  have heig_oφ : ∫ p : Plane, euclidDot (dother p) (dφ p) = 0 := by
    rw [heig_o φ dφ hφ]
    have heq : (fun p : Plane => other p * φ p) = fun p => φ p * other p := by ext p; ring
    rw [heq, hφ_o, mul_zero]
  have huφ_ibp :
      (∫ p : Plane, u p * euclidDot e (dφ p)) + (∫ p : Plane, φ p * euclidDot e (du p)) = 0 := by
    have hw := hu.mul_memW11Zero hφ
    have h0 := hw.integral_dirDeriv_eq_zero e
    have hi1 : Integrable (fun p => u p * euclidDot e (dφ p)) := hu.integrable_mul_dirDeriv hφ e
    have hi2 : Integrable (fun p => φ p * euclidDot e (du p)) := hφ.integrable_mul_dirDeriv hu e
    have heq :
        (fun p : Plane =>
          euclidDot e (u p * (dφ p).1 + φ p * (du p).1, u p * (dφ p).2 + φ p * (du p).2)) =
          fun p => u p * euclidDot e (dφ p) + φ p * euclidDot e (du p) := by
      ext p; unfold euclidDot; ring
    rw [heq, integral_add_fn hi1 hi2] at h0
    exact h0
  have hau_φ : ∫ p : Plane, u p * (a p * φ p) = ∫ p : Plane, (φ p) ^ 2 := by
    have heq : (fun p : Plane => (φ p) ^ 2) =
        fun p => (u p * (a p * φ p) - b₁ * (φ p * u p)) - b₂ * (φ p * other p) := by
      ext p; dsimp only [φ]; ring
    have hi0 := hu.integrable_mul haφ
    have hi1 := hφ.integrable_mul hu
    have hi2 := hφ.integrable_mul ho
    rw [heq, integral_sub_fn (integrable_sub_fn hi0 (hi1.const_mul b₁)) (hi2.const_mul b₂),
      integral_sub_fn hi0 (hi1.const_mul b₁), integral_const_mul, integral_const_mul,
      hφ_u, hφ_o]
    ring
  have henergy_φ :
      ∫ p : Plane, euclidDot (dφ p) (dφ p) =
        lam * (∫ p : Plane, (φ p) ^ 2) - 2 * (∫ p : Plane, φ p * euclidDot e (du p)) := by
    have h1 :
        ∫ p : Plane, euclidDot (dφ p) (dφ p) =
          ∫ p : Plane, euclidDot (e.1 * u p + a p * (du p).1, e.2 * u p + a p * (du p).2) (dφ p) := by
      have heq :
          (fun p : Plane => euclidDot (dφ p) (dφ p)) =
            fun p =>
              (euclidDot (e.1 * u p + a p * (du p).1, e.2 * u p + a p * (du p).2) (dφ p) -
                b₁ * euclidDot (du p) (dφ p)) - b₂ * euclidDot (dother p) (dφ p) := by
        ext p; dsimp only [dφ, euclidDot]; ring
      have hi0 := hau.integrable_grad_dot hφ
      have hi1 := hu.integrable_grad_dot hφ
      have hi2 := ho.integrable_grad_dot hφ
      rw [heq, integral_sub_fn (integrable_sub_fn hi0 (hi1.const_mul b₁)) (hi2.const_mul b₂),
        integral_sub_fn hi0 (hi1.const_mul b₁), integral_const_mul, integral_const_mul,
        heig_uφ, heig_oφ]
      ring
    have h2 :
        (fun p : Plane =>
          euclidDot (e.1 * u p + a p * (du p).1, e.2 * u p + a p * (du p).2) (dφ p)) =
          fun p =>
            (u p * euclidDot e (dφ p) - φ p * euclidDot e (du p)) +
              euclidDot (du p) (e.1 * φ p + a p * (dφ p).1, e.2 * φ p + a p * (dφ p).2) := by
      ext p; dsimp only [euclidDot]; ring
    have hi_udφ : Integrable (fun p => u p * euclidDot e (dφ p)) := hu.integrable_mul_dirDeriv hφ e
    have hi_φdu : Integrable (fun p => φ p * euclidDot e (du p)) := hφ.integrable_mul_dirDeriv hu e
    have hi_gaφ := hu.integrable_grad_dot haφ
    rw [h1, h2, integral_add_fn (integrable_sub_fn hi_udφ hi_φdu) hi_gaφ, integral_sub_fn hi_udφ hi_φdu,
      heig_aφ, hau_φ]
    linarith [huφ_ibp]
  have hkey1 :
      (S.lam3 - lam) * (∫ p : Plane, (φ p) ^ 2) ≤
        -2 * (∫ p : Plane, φ p * euclidDot e (du p)) := by
    linarith [hrr_φ, henergy_φ]
  -- Step 3: Evaluate `-2 ∫ φ ⟨e, du⟩ = 1 + (lam - lam') b₂^2` and `∫ u ⟨e, du⟩ = 0`
  have hu_du_zero : ∫ p : Plane, u p * euclidDot e (du p) = 0 := by
    have hw := hu.mul_memW11Zero hu
    have h0 := hw.integral_dirDeriv_eq_zero e
    have heq :
        (fun p : Plane =>
          euclidDot e (u p * (du p).1 + u p * (du p).1, u p * (du p).2 + u p * (du p).2)) =
          fun p => 2 * (u p * euclidDot e (du p)) := by
      ext p; unfold euclidDot; ring
    rw [heq, integral_const_mul] at h0
    linarith
  have hau_du : ∫ p : Plane, (a p * u p) * euclidDot e (du p) = -(1 / 2 : ℝ) := by
    have hw := hu.mul_memW11Zero hu
    obtain ⟨_, hibp⟩ := hw.integral_affine_mul_dirDeriv S.isBounded_domain e 0 e
    have hsq : (fun p : Plane => u p * u p) = fun p => (u p) ^ 2 := by ext p; ring
    rw [he_unit, hsq, hnorm_u, mul_one] at hibp
    have heq :
        (fun p : Plane =>
          (euclidDot e p - 0) *
            euclidDot e (u p * (du p).1 + u p * (du p).1, u p * (du p).2 + u p * (du p).2)) =
          fun p => 2 * ((a p * u p) * euclidDot e (du p)) := by
      ext p; dsimp only [a, euclidDot]; ring
    rw [heq, integral_const_mul] at hibp
    linarith
  have hphi_du :
      -2 * (∫ p : Plane, φ p * euclidDot e (du p)) = 1 + (lam - lam') * b₂ ^ 2 := by
    have heq :
        (fun p : Plane => φ p * euclidDot e (du p)) =
          fun p =>
            ((a p * u p) * euclidDot e (du p) - b₁ * (u p * euclidDot e (du p))) -
              b₂ * (other p * euclidDot e (du p)) := by
      ext p; dsimp only [φ]; ring
    have hi_audu : Integrable (fun p => (a p * u p) * euclidDot e (du p)) := hau.integrable_mul_dirDeriv hu e
    have hi_udu : Integrable (fun p => u p * euclidDot e (du p)) := hu.integrable_mul_dirDeriv hu e
    have hi_odu : Integrable (fun p => other p * euclidDot e (du p)) := ho.integrable_mul_dirDeriv hu e
    rw [heq, integral_sub_fn (integrable_sub_fn hi_audu (hi_udu.const_mul b₁)) (hi_odu.const_mul b₂),
      integral_sub_fn hi_audu (hi_udu.const_mul b₁), integral_const_mul, integral_const_mul,
      hau_du, hu_du_zero, hc_cross, ← hb₂_eq]
    ring
  -- Step 4: Nonnegativity of `∫ (((lam3 - lam)/2) * φ + ψ)^2` where `ψ = ⟨e, du⟩ - c_o * other`
  set c_o : ℝ := ∫ p : Plane, other p * euclidDot e (du p)
  have hc_o_eq : c_o = ((lam - lam') / 2) * b₂ := by rw [hc_cross, ← hb₂_eq]
  let ψ : Plane → ℝ := fun p => euclidDot e (du p) - c_o * other p
  have hdu_asm : AEStronglyMeasurable (fun p => euclidDot e (du p)) volume :=
    (hu.aestronglyMeasurable_grad_fst.const_mul e.1).add
      (hu.aestronglyMeasurable_grad_snd.const_mul e.2)
  have hdu_sq_int : Integrable (fun p => (euclidDot e (du p)) ^ 2) := hu.integrable_dirDeriv_sq e
  have hi_odu : Integrable (fun p => other p * euclidDot e (du p)) :=
    integrable_mul_of_integrable_sq ho.aestronglyMeasurable_val hdu_asm ho.integrable_sq hdu_sq_int
  have hnorm_ψ :
      ∫ p : Plane, (ψ p) ^ 2 = (∫ p : Plane, (euclidDot e (du p)) ^ 2) - c_o ^ 2 := by
    have heq : (fun p : Plane => (ψ p) ^ 2) =
        fun p =>
          ((euclidDot e (du p)) ^ 2 + c_o ^ 2 * (other p) ^ 2) -
            (2 * c_o) * (other p * euclidDot e (du p)) := by
      ext p; dsimp only [ψ]; ring
    rw [heq, integral_sub_fn (integrable_add_fn hdu_sq_int (ho.integrable_sq.const_mul (c_o ^ 2)))
      (hi_odu.const_mul (2 * c_o)),
      integral_add_fn hdu_sq_int (ho.integrable_sq.const_mul (c_o ^ 2)),
      integral_const_mul, integral_const_mul, hnorm_o]
    dsimp only [c_o]; ring
  have hφ_ψ : ∫ p : Plane, φ p * ψ p = ∫ p : Plane, φ p * euclidDot e (du p) := by
    have heq : (fun p : Plane => φ p * ψ p) =
        fun p => φ p * euclidDot e (du p) - c_o * (φ p * other p) := by
      ext p; dsimp only [ψ]; ring
    have hi_φdu := integrable_mul_of_integrable_sq hφ.aestronglyMeasurable_val hdu_asm
      hφ.integrable_sq hdu_sq_int
    have hi_φo := hφ.integrable_mul ho
    rw [heq, integral_sub_fn hi_φdu (hi_φo.const_mul c_o), integral_const_mul, hφ_o, mul_zero, sub_zero]
  set δ : ℝ := S.lam3 - lam
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hlam_le
  have hsq_nn : 0 ≤ ∫ p : Plane, ((δ / 2) * φ p + ψ p) ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hψ_asm : AEStronglyMeasurable ψ volume :=
    hdu_asm.sub (ho.aestronglyMeasurable_val.const_mul c_o)
  have hψ_sq_int : Integrable (fun p => (ψ p) ^ 2) := by
    have heq : (fun p : Plane => (ψ p) ^ 2) =
        fun p =>
          ((euclidDot e (du p)) ^ 2 + c_o ^ 2 * (other p) ^ 2) -
            (2 * c_o) * (other p * euclidDot e (du p)) := by
      ext p; dsimp only [ψ]; ring
    rw [heq]
    exact (integrable_add_fn hdu_sq_int (ho.integrable_sq.const_mul (c_o ^ 2))).sub (hi_odu.const_mul (2 * c_o))
  have hi_φψ := integrable_mul_of_integrable_sq hφ.aestronglyMeasurable_val hψ_asm
    hφ.integrable_sq hψ_sq_int
  have hexp :
      (fun p : Plane => ((δ / 2) * φ p + ψ p) ^ 2) =
        fun p => ((δ ^ 2 / 4) * (φ p) ^ 2 + δ * (φ p * ψ p)) + (ψ p) ^ 2 := by
    ext p; ring
  rw [hexp,
    integral_add_fn (integrable_add_fn (hφ.integrable_sq.const_mul (δ ^ 2 / 4)) (hi_φψ.const_mul δ)) hψ_sq_int,
    integral_add_fn (hφ.integrable_sq.const_mul (δ ^ 2 / 4)) (hi_φψ.const_mul δ),
    integral_const_mul, integral_const_mul, hφ_ψ, hnorm_ψ] at hsq_nn
  have hmul_key : δ * (δ * ∫ p : Plane, (φ p) ^ 2) ≤ δ * (-2 * ∫ p : Plane, φ p * euclidDot e (du p)) :=
    mul_le_mul_of_nonneg_left hkey1 hδ_nn
  rw [← hb₂_eq]
  rw [hc_o_eq] at hsq_nn
  nlinarith [hsq_nn, hmul_key, hphi_du]

/-- **Yang's First Inequality** (`n = m = 2`, proved from first principles on `Ω ⊂ ℝ²`):
`(lam3 - lam1) * (lam3 - 3 * lam1) + (lam3 - lam2) * (lam3 - 3 * lam2) ≤ 0`. -/
theorem yang_first_inequality_planar :
    (S.lam3 - S.lam1) * (S.lam3 - 3 * S.lam1) +
      (S.lam3 - S.lam2) * (S.lam3 - 3 * S.lam2) ≤ 0 := by
  have horth21 : ∫ p : Plane, S.u2 p * S.u1 p = 0 := by
    have heq : (fun p : Plane => S.u2 p * S.u1 p) = fun p => S.u1 p * S.u2 p := by ext p; ring
    rw [heq, S.orth_u1_u2]
  have hrr_swap : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
      MemH1Zero Ω φ dφ →
      (∫ p : Plane, φ p * S.u2 p = 0) →
      (∫ p : Plane, φ p * S.u1 p = 0) →
      S.lam3 * ∫ p : Plane, (φ p) ^ 2 ≤ ∫ p : Plane, euclidDot (dφ p) (dφ p) :=
    fun φ dφ hφ h2 h1 => S.rayleigh_lam3 φ dφ hφ h1 h2
  have hlam1_le : S.lam1 ≤ S.lam3 := S.lam1_le_lam2.trans S.lam2_le_lam3
  have hm_x := S.mixed_eigen_dirDeriv_eq (1, 0)
  have hm_y := S.mixed_eigen_dirDeriv_eq (0, 1)
  have hc1_x : ∫ p : Plane, S.u2 p * euclidDot (1, 0) (S.du1 p) =
      ((S.lam1 - S.lam2) / 2) * ∫ p : Plane, euclidDot (1, 0) p * (S.u1 p * S.u2 p) := by
    linarith [hm_x.2]
  have hc1_y : ∫ p : Plane, S.u2 p * euclidDot (0, 1) (S.du1 p) =
      ((S.lam1 - S.lam2) / 2) * ∫ p : Plane, euclidDot (0, 1) p * (S.u1 p * S.u2 p) := by
    linarith [hm_y.2]
  have hc2_x : ∫ p : Plane, S.u1 p * euclidDot (1, 0) (S.du2 p) =
      ((S.lam2 - S.lam1) / 2) * ∫ p : Plane, euclidDot (1, 0) p * (S.u2 p * S.u1 p) := by
    have heq :
        (fun p : Plane => euclidDot (1, 0) p * (S.u2 p * S.u1 p)) =
          fun p => euclidDot (1, 0) p * (S.u1 p * S.u2 p) := by ext p; ring
    rw [heq, hm_x.1]
  have hc2_y : ∫ p : Plane, S.u1 p * euclidDot (0, 1) (S.du2 p) =
      ((S.lam2 - S.lam1) / 2) * ∫ p : Plane, euclidDot (0, 1) p * (S.u2 p * S.u1 p) := by
    have heq :
        (fun p : Plane => euclidDot (0, 1) p * (S.u2 p * S.u1 p)) =
          fun p => euclidDot (0, 1) p * (S.u1 p * S.u2 p) := by ext p; ring
    rw [heq, hm_y.1]
  have hb1_x := S.yang_single_axis_bound S.memH1_u1 S.memH1_u2 S.norm_sq_u1 S.norm_sq_u2
    S.orth_u1_u2 S.weak_eigen_u1 S.weak_eigen_u2 S.rayleigh_lam3 hlam1_le
    (by norm_num [euclidDot] : euclidDot (1, 0) (1, 0) = 1) hc1_x
  have hb1_y := S.yang_single_axis_bound S.memH1_u1 S.memH1_u2 S.norm_sq_u1 S.norm_sq_u2
    S.orth_u1_u2 S.weak_eigen_u1 S.weak_eigen_u2 S.rayleigh_lam3 hlam1_le
    (by norm_num [euclidDot] : euclidDot (0, 1) (0, 1) = 1) hc1_y
  have hb2_x := S.yang_single_axis_bound S.memH1_u2 S.memH1_u1 S.norm_sq_u2 S.norm_sq_u1
    horth21 S.weak_eigen_u2 S.weak_eigen_u1 hrr_swap S.lam2_le_lam3
    (by norm_num [euclidDot] : euclidDot (1, 0) (1, 0) = 1) hc2_x
  have hb2_y := S.yang_single_axis_bound S.memH1_u2 S.memH1_u1 S.norm_sq_u2 S.norm_sq_u1
    horth21 S.weak_eigen_u2 S.weak_eigen_u1 hrr_swap S.lam2_le_lam3
    (by norm_num [euclidDot] : euclidDot (0, 1) (0, 1) = 1) hc2_y
  have hcomm_x :
      ∫ p : Plane, euclidDot (1, 0) p * (S.u2 p * S.u1 p) =
        ∫ p : Plane, euclidDot (1, 0) p * (S.u1 p * S.u2 p) := by
    congr 1; ext p; ring
  have hcomm_y :
      ∫ p : Plane, euclidDot (0, 1) p * (S.u2 p * S.u1 p) =
        ∫ p : Plane, euclidDot (0, 1) p * (S.u1 p * S.u2 p) := by
    congr 1; ext p; ring
  rw [hcomm_x] at hb2_x
  rw [hcomm_y] at hb2_y
  have hgrad1 :
      (∫ p : Plane, (euclidDot (1, 0) (S.du1 p)) ^ 2) +
        (∫ p : Plane, (euclidDot (0, 1) (S.du1 p)) ^ 2) = S.lam1 := by
    rw [← integral_add_fn (S.memH1_u1.integrable_dirDeriv_sq (1, 0))
      (S.memH1_u1.integrable_dirDeriv_sq (0, 1)), ← S.energy_u1]
    congr 1; ext p; unfold euclidDot; ring
  have hgrad2 :
      (∫ p : Plane, (euclidDot (1, 0) (S.du2 p)) ^ 2) +
        (∫ p : Plane, (euclidDot (0, 1) (S.du2 p)) ^ 2) = S.lam2 := by
    rw [← integral_add_fn (S.memH1_u2.integrable_dirDeriv_sq (1, 0))
      (S.memH1_u2.integrable_dirDeriv_sq (0, 1)), ← S.energy_u2]
    congr 1; ext p; unfold euclidDot; ring
  set B : ℝ :=
    (∫ p : Plane, euclidDot (1, 0) p * (S.u1 p * S.u2 p)) ^ 2 +
      (∫ p : Plane, euclidDot (0, 1) p * (S.u1 p * S.u2 p)) ^ 2
  have hsum1 :
      (S.lam3 - S.lam1) * (2 + (S.lam1 - S.lam2) * B) ≤
        4 * S.lam1 - (S.lam1 - S.lam2) ^ 2 * B := by
    dsimp only [B]
    linarith [hb1_x, hb1_y, hgrad1]
  have hsum2 :
      (S.lam3 - S.lam2) * (2 + (S.lam2 - S.lam1) * B) ≤
        4 * S.lam2 - (S.lam2 - S.lam1) ^ 2 * B := by
    dsimp only [B]
    linarith [hb2_x, hb2_y, hgrad2]
  have hw1 := mul_le_mul_of_nonneg_left hsum1 (sub_nonneg.mpr hlam1_le)
  have hw2 := mul_le_mul_of_nonneg_left hsum2 (sub_nonneg.mpr S.lam2_le_lam3)
  nlinarith [hw1, hw2]

/-- Normalized ratio consequence of Yang's first inequality (`(y - 1)(y - 3) + (y - x)(y - 3x) ≤ 0`). -/
theorem yang_ratio_quadratic_nonpos :
    let x := S.lam2 / S.lam1
    let y := S.lam3 / S.lam1
    (y - 1) * (y - 3) + (y - x) * (y - 3 * x) ≤ 0 := by
  intro x y
  have hpos : 0 < S.lam1 := S.lam1_pos
  have hpos2 : 0 < S.lam1 ^ 2 := sq_pos_of_pos hpos
  have hyang := S.yang_first_inequality_planar
  have hident :
      ((y - 1) * (y - 3) + (y - x) * (y - 3 * x)) * S.lam1 ^ 2 =
        (S.lam3 - S.lam1) * (S.lam3 - 3 * S.lam1) +
          (S.lam3 - S.lam2) * (S.lam3 - 3 * S.lam2) := by
    dsimp only [x, y]
    field_simp [hpos.ne']
  nlinarith [hyang, hident, hpos2]

/-- Lemma 5.4 (`lem:yang`): if `lam2 / lam1 ≤ 189 / 125` (`1.512`), then
`lam3 / lam1 < 368713 / 100000 < 3775663 / 1024000` and
`(lam2 + lam3) / lam1 < 519913 / 100000 < 5400747 / 1024000`. -/
theorem yang_ratio_bounds_le_start (hx_hi : S.lam2 / S.lam1 ≤ 189 / 125) :
    S.lam3 / S.lam1 < 368713 / 100000 ∧
    S.lam3 / S.lam1 < 3775663 / 1024000 ∧
    (S.lam2 + S.lam3) / S.lam1 < 519913 / 100000 ∧
    (S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hx_lo : 1 ≤ x := (one_le_div S.lam1_pos).mpr S.lam1_le_lam2
  have hq : (y - 1) * (y - 3) + (y - x) * (y - 3 * x) ≤ 0 := S.yang_ratio_quadratic_nonpos
  -- Complete the square: `(y - (1 + x))^2 ≤ 2x - (1 + x^2)/2 = (3 - (x - 2)^2) / 2 ≤ 21577 / 15625`
  have hcomp : (y - (1 + x)) ^ 2 ≤ (3 - (x - 2) ^ 2) / 2 := by nlinarith [hq]
  have hdisc_mono : (3 - (x - 2) ^ 2) / 2 ≤ 21577 / 15625 := by
    have hsq_ge : ((189 / 125 : ℝ) - 2) ^ 2 ≤ (x - 2) ^ 2 := by nlinarith [hx_lo, hx_hi]
    linarith [hsq_ge]
  have hrad_lt : (21577 / 15625 : ℝ) < (117513 / 100000) ^ 2 := by norm_num
  have hsq_lt : (y - (1 + x)) ^ 2 < (117513 / 100000 : ℝ) ^ 2 :=
    (hcomp.trans hdisc_mono).trans_lt hrad_lt
  have hy_sub_lt : y - (1 + x) < 117513 / 100000 := by
    by_contra hge
    push Not at hge
    have : (117513 / 100000 : ℝ) ^ 2 ≤ (y - (1 + x)) ^ 2 := by nlinarith
    linarith
  have hy_lt : y < 368713 / 100000 := by linarith [hy_sub_lt, hx_hi]
  have hsum_eq : (S.lam2 + S.lam3) / S.lam1 = x + y := add_div S.lam2 S.lam3 S.lam1
  have hxy_lt : x + y < 519913 / 100000 := by linarith [hy_lt, hx_hi]
  refine ⟨hy_lt, hy_lt.trans (by norm_num), ?_, ?_⟩
  · rw [hsum_eq]; exact hxy_lt
  · rw [hsum_eq]; exact hxy_lt.trans (by norm_num)

end DirichletFirstThreeSpectrum

end

end TruthMines.DirichletEigenvalueRatioBounds
