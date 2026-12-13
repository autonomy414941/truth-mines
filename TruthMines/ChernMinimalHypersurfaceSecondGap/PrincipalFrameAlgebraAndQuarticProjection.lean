import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Principal-Frame Curvature Jets and Coupled Jacobi–Orthogonal-Projection Identities

Establishes the foundational algebraic and analytic infrastructure for **Chern's Second Gap
Conjecture** on complete minimal hypersurfaces `X : Mⁿ → 𝕊ⁿ⁺¹(1)` with constant scalar curvature.
Note on formalization boundary: because Mathlib does not yet formalize isometric minimal immersions
into spheres, their Gauss–Codazzi–Ricci–Simons curvature equations, or the PDE Omori–Yau maximum
principle on complete Riemannian manifolds, this directory axiomatizes the geometric input via the
principal-frame 4-jet record `CSCMinimalHypersurfaceJet` and the maximum-principle model structures
`CompactCSCMinimalHypersurfaceModel` and `CompleteCSCMinimalHypersurfaceModel`, and verifies three
concrete non-vacuous isoparametric witnesses (`S = 0`, `S = n`, `S = 2 n` at `n = 3`).

1. **`CSCMinimalHypersurfaceJet`**: exact principal-frame second-fundamental-form, Codazzi
   third-order, and Gauss–Ricci–Simons–Peng–Terng fourth-order jet at a point of a minimal
   hypersurface in the unit sphere with constant squared norm `S = |h|²`, accompanied by
   three explicit non-vacuous isoparametric witnesses (`equatorJet` at `S = 0`,
   `cliffordSymmetricJet` at `S = n` for all even `n = 2 m`, and `cartan3dJet` at
   `S = 2 n = 6` for `n = 3` with `h₁₂₃² = 3`).
2. **Projector-trace proof of the Jacobi four-block trace inequality and coupled
   Jacobi–projection identities**: proves `2 S f + ((n - 1) / (n - 2)) f₃² ≤ (1 - 2 / n) S³`,
   the unrelaxed singularity-free general-`μ` residual inequality
   `sharpened_general_mu_projection_bound` (`αₙ = (n - 2) / (n - 3)`), and the singularity-free
   coupled `(uJac, aEff, wJac)` decomposition of `∑ λᵢ² aᵢ²`, `∑ λᵢ³ aᵢ`, and `|φ_{*,μ}|²`
   powering the totally symmetrized fourth-order Cauchy–Schwarz inequality.
-/

set_option autoImplicit false

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

open scoped BigOperators

/-! ## Finite-sum Cauchy–Schwarz helper -/

/-- Finite-sum Cauchy–Schwarz inequality `(∑ i ∈ s, u i * v i)² ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2)`. -/
theorem sq_sum_mul_le_sum_sq_mul_sum_sq {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, (u i) ^ 2) * (∑ i ∈ s, (v i) ^ 2) := by
  have hnonneg :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA :
      (∑ i ∈ s, ∑ j ∈ s, (u i * v j) ^ 2) =
        (∑ i ∈ s, (u i) ^ 2) * (∑ j ∈ s, (v j) ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hB :
      (∑ i ∈ s, ∑ j ∈ s, (u j * v i) ^ 2) =
        (∑ i ∈ s, (u i) ^ 2) * (∑ j ∈ s, (v j) ^ 2) := by
    rw [Finset.sum_comm]
    exact hA
  have hC :
      (∑ i ∈ s, ∑ j ∈ s, 2 * (u i * v j) * (u j * v i)) =
        2 * (∑ i ∈ s, u i * v i) ^ 2 := by
    rw [sq, Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2) =
        (∑ i ∈ s, ∑ j ∈ s, (u i * v j) ^ 2) -
          (∑ i ∈ s, ∑ j ∈ s, 2 * (u i * v j) * (u j * v i)) +
          (∑ i ∈ s, ∑ j ∈ s, (u j * v i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

/-! ## Pointwise Principal-Frame Jet of a CSC Minimal Hypersurface in `𝕊ⁿ⁺¹(1)` -/

/-- Kronecker delta on `Fin n` valued in `ℝ`. -/
def kroneckerReal {n : ℕ} (i j : Fin n) : ℝ :=
  if i = j then 1 else 0

@[simp]
theorem kroneckerReal_self {n : ℕ} (i : Fin n) : kroneckerReal i i = 1 := by
  simp [kroneckerReal]

theorem kroneckerReal_comm {n : ℕ} (i j : Fin n) : kroneckerReal i j = kroneckerReal j i := by
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [kroneckerReal, h, h']

theorem sum_kroneckerReal_mul {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (∑ j : Fin n, kroneckerReal i j * f j) = f i := by
  classical
  have hcongr :
      (∑ j : Fin n, kroneckerReal i j * f j) = ∑ j : Fin n, if j = i then f j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp [kroneckerReal]
    · have h' : j ≠ i := fun hji => h hji.symm
      simp [kroneckerReal, h, h']
  rw [hcongr]
  simp

theorem sum_mul_kroneckerReal {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (∑ j : Fin n, f j * kroneckerReal j i) = f i := by
  have hcongr :
      (∑ j : Fin n, f j * kroneckerReal j i) = ∑ j : Fin n, kroneckerReal i j * f j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [kroneckerReal_comm, mul_comm]
  rw [hcongr, sum_kroneckerReal_mul]

/-- **Sharp Zero-Sum Cubic Skewness Inequality**:
for any `n ≥ 3` and any real vector `v : Fin n → ℝ` with `∑ i, v i = 0`,
`(∑ i, (v i) ^ 3) ^ 2 ≤ ((n - 2) ^ 2 / (n * (n - 1))) * (∑ i, (v i) ^ 2) ^ 3`.
Proved purely algebraically via Cauchy–Schwarz on the rank-`(n - 2)` orthogonal projector
`P_{ij} = δ_{ij} - 1 / n - v_i v_j / F` and compressed multiplication operator
`B_{ij} = P_{ij} v_j - w_i v_j / F`. -/
theorem sq_sum_cube_le_of_sum_zero {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ)
    (hv0 : ∑ i : Fin n, v i = 0) :
    (∑ i : Fin n, (v i) ^ 3) ^ 2 ≤
      (((n : ℝ) - 2) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) *
        (∑ i : Fin n, (v i) ^ 2) ^ 3 := by
  have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
  set F : ℝ := ∑ i : Fin n, (v i) ^ 2
  set S3 : ℝ := ∑ i : Fin n, (v i) ^ 3
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hF_nn with hF0 | hF_pos
  · have hv_zero : ∀ i : Fin n, v i = 0 := by
      intro i
      have hle : (v i) ^ 2 ≤ F :=
        Finset.single_le_sum (f := fun j : Fin n => (v j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← hF0] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hS3_zero : S3 = 0 := by
      dsimp only [S3]; simp [hv_zero]
    rw [hS3_zero, ← hF0]
    simp
  · have hF_ne : F ≠ 0 := ne_of_gt hF_pos
    let w : Fin n → ℝ := fun i => (v i) ^ 2 - F / (n : ℝ) - (S3 / F) * v i
    have hw_sum : ∑ i : Fin n, w i = 0 := by
      dsimp only [w]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hv0,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change F - (n : ℝ) * (F / (n : ℝ)) - S3 / F * 0 = 0
      field_simp [hn0]; ring
    have hw_v : ∑ i : Fin n, v i * w i = 0 := by
      have hexp :
          (∑ i : Fin n, v i * w i) =
            S3 - (F / (n : ℝ)) * (∑ i : Fin n, v i) - (S3 / F) * F := by
        dsimp only [w, S3, F]
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hv0]
      field_simp [hF_ne]; ring
    have hv4_eq :
        (∑ i : Fin n, (v i) ^ 4) =
          F ^ 2 / (n : ℝ) + S3 ^ 2 / F + (∑ i : Fin n, (w i) ^ 2) := by
      have hw_sq :
          (∑ i : Fin n, (w i) ^ 2) =
            (∑ i : Fin n, (v i) ^ 2 * w i) -
              (F / (n : ℝ)) * (∑ i : Fin n, w i) -
              (S3 / F) * (∑ i : Fin n, v i * w i) := by
        simp only [sq (w _), ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [show w i * w i = ((v i) ^ 2 - F / (n : ℝ) - (S3 / F) * v i) * w i by rfl]
        ring
      have hv2_w :
          (∑ i : Fin n, (v i) ^ 2 * w i) =
            (∑ i : Fin n, (v i) ^ 4) - (F / (n : ℝ)) * F - (S3 / F) * S3 := by
        dsimp only [w]
        rw [show (F / (n : ℝ)) * F = (F / (n : ℝ)) * (∑ i : Fin n, (v i) ^ 2) by rfl]
        rw [show (S3 / F) * S3 = (S3 / F) * (∑ i : Fin n, (v i) ^ 3) by rfl]
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hw_sum, hw_v, hv2_w] at hw_sq
      have hrew : (F / (n : ℝ)) * F = F ^ 2 / (n : ℝ) ∧ (S3 / F) * S3 = S3 ^ 2 / F := by
        constructor <;> ring
      linarith [hw_sq, hrew.1, hrew.2]
    let P : Fin n → Fin n → ℝ := fun i j =>
      kroneckerReal i j - 1 / (n : ℝ) - (v i * v j) / F
    have hP_symm : ∀ i j : Fin n, P i j = P j i := by
      intro i j; dsimp only [P]; rw [kroneckerReal_comm]; ring
    have hP_one : ∀ i : Fin n, (∑ k : Fin n, P i k) = 0 := by
      intro i
      have hx :
          (∑ k : Fin n, P i k) =
            (∑ k : Fin n, kroneckerReal i k) - (∑ _ : Fin n, (1 / (n : ℝ))) -
              (v i / F) * (∑ k : Fin n, v k) := by
        dsimp only [P]
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hkr : (∑ k : Fin n, kroneckerReal i k) = 1 := by
        simpa using sum_kroneckerReal_mul i (fun _ => (1 : ℝ))
      rw [hx, hkr, hv0]
      simp [Finset.sum_const, nsmul_eq_mul, hn0]
    have hP_v : ∀ i : Fin n, (∑ k : Fin n, P i k * v k) = 0 := by
      intro i
      have hx :
          (∑ k : Fin n, P i k * v k) =
            (∑ k : Fin n, kroneckerReal i k * v k) - (1 / (n : ℝ)) * (∑ k : Fin n, v k) -
              (v i / F) * F := by
        dsimp only [P]
        rw [show (v i / F) * F = (v i / F) * (∑ k : Fin n, (v k) ^ 2) by rfl]
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hx, sum_kroneckerReal_mul, hv0]
      field_simp [hF_ne]; ring
    have hP_idem : ∀ i j : Fin n, (∑ k : Fin n, P i k * P k j) = P i j := by
      intro i j
      have hx :
          (∑ k : Fin n, P i k * P k j) =
            (∑ k : Fin n, P i k * kroneckerReal k j) - (1 / (n : ℝ)) * (∑ k : Fin n, P i k) -
              (v j / F) * (∑ k : Fin n, P i k * v k) := by
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [P]; ring
      rw [hx, sum_mul_kroneckerReal, hP_one i, hP_v i]; ring
    have hP_norm : (∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2) = (n : ℝ) - 2 := by
      have hrow : ∀ i : Fin n, (∑ j : Fin n, (P i j) ^ 2) = P i i := by
        intro i
        calc
          (∑ j : Fin n, (P i j) ^ 2) = ∑ j : Fin n, P i j * P j i := by
            refine Finset.sum_congr rfl fun j _ => by rw [hP_symm j i, sq]
          _ = P i i := hP_idem i i
      simp_rw [hrow]
      have hx :
          (∑ i : Fin n, P i i) =
            (∑ _ : Fin n, (1 : ℝ)) - (∑ _ : Fin n, (1 / (n : ℝ))) - (1 / F) * F := by
        dsimp only [P]
        rw [show (1 / F) * F = (1 / F) * (∑ i : Fin n, (v i) ^ 2) by rfl]
        simp only [kroneckerReal_self, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hx]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn0, hF_ne]; ring
    have hP_v2 : ∀ i : Fin n, (∑ k : Fin n, P i k * (v k) ^ 2) = w i := by
      intro i
      have hx :
          (∑ k : Fin n, P i k * (v k) ^ 2) =
            (∑ k : Fin n, kroneckerReal i k * (v k) ^ 2) - (1 / (n : ℝ)) * F -
              (v i / F) * S3 := by
        dsimp only [P]
        rw [show (1 / (n : ℝ)) * F = (1 / (n : ℝ)) * (∑ k : Fin n, (v k) ^ 2) by rfl]
        rw [show (v i / F) * S3 = (v i / F) * (∑ k : Fin n, (v k) ^ 3) by rfl]
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hx, sum_kroneckerReal_mul]
      dsimp only [w]; ring
    let B : Fin n → Fin n → ℝ := fun i j => P i j * v j - (w i * v j) / F
    have hBP : (∑ i : Fin n, ∑ j : Fin n, B i j * P i j) = -S3 / F := by
      have hexp :
          (∑ i : Fin n, ∑ j : Fin n, B i j * P i j) =
            (∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * v j) -
              ∑ i : Fin n, (w i / F) * (∑ j : Fin n, P i j * v j) := by
        dsimp only [B]
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hP_v, mul_zero, Finset.sum_const_zero, sub_zero] at hexp
      rw [hexp, Finset.sum_comm]
      have hcol : ∀ j : Fin n, (∑ i : Fin n, (P i j) ^ 2 * v j) = P j j * v j := by
        intro j
        rw [← Finset.sum_mul]
        have hq : (∑ i : Fin n, (P i j) ^ 2) = P j j := by
          calc
            (∑ i : Fin n, (P i j) ^ 2) = ∑ i : Fin n, P j i * P i j := by
              refine Finset.sum_congr rfl fun i _ => by rw [hP_symm i j, sq]
            _ = P j j := hP_idem j j
        rw [hq]
      simp_rw [hcol]
      have htr :
          (∑ j : Fin n, P j j * v j) =
            (1 - 1 / (n : ℝ)) * (∑ j : Fin n, v j) - (1 / F) * S3 := by
        dsimp only [P]
        rw [show (1 / F) * S3 = (1 / F) * (∑ j : Fin n, (v j) ^ 3) by rfl]
        simp only [kroneckerReal_self, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [htr, hv0]; ring
    have hB_norm :
        (∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2) =
          (((n : ℝ) - 2) / (n : ℝ)) * F - S3 ^ 2 / F ^ 2 -
            (2 / F) * (∑ i : Fin n, (w i) ^ 2) := by
      have hrow :
          ∀ i : Fin n,
            (∑ j : Fin n, (B i j) ^ 2) =
              (∑ j : Fin n, (P i j) ^ 2 * (v j) ^ 2) - (w i) ^ 2 / F := by
        intro i
        dsimp only [B]
        have hx :
            (∑ j : Fin n, (P i j * v j - w i * v j / F) ^ 2) =
              (∑ j : Fin n, (P i j) ^ 2 * (v j) ^ 2) -
                (2 * w i / F) * (∑ j : Fin n, P i j * (v j) ^ 2) +
                ((w i) ^ 2 / F ^ 2) * F := by
          rw [show ((w i) ^ 2 / F ^ 2) * F =
            ∑ j : Fin n, ((w i) ^ 2 / F ^ 2) * (v j) ^ 2 by rw [← Finset.mul_sum]]
          simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hx, hP_v2 i]
        field_simp [hF_ne]; ring
      simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.sum_div]
      have hcol :
          (∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * (v j) ^ 2) =
            ∑ j : Fin n, (v j) ^ 2 * P j j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul]
        have hq : (∑ i : Fin n, (P i j) ^ 2) = P j j := by
          calc
            (∑ i : Fin n, (P i j) ^ 2) = ∑ i : Fin n, P j i * P i j := by
              refine Finset.sum_congr rfl fun i _ => by rw [hP_symm i j, sq]
            _ = P j j := hP_idem j j
        rw [hq]; ring
      rw [hcol]
      have hv2P :
          (∑ j : Fin n, (v j) ^ 2 * P j j) =
            F - (1 / (n : ℝ)) * F - (1 / F) * (∑ j : Fin n, (v j) ^ 4) := by
        dsimp only [P]
        rw [show F - (1 / (n : ℝ)) * F - (1 / F) * (∑ j : Fin n, (v j) ^ 4) =
          (∑ j : Fin n, (v j) ^ 2) - (1 / (n : ℝ)) * (∑ j : Fin n, (v j) ^ 2) -
            (1 / F) * (∑ j : Fin n, (v j) ^ 4) by rfl]
        simp only [kroneckerReal_self, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hv2P, hv4_eq]
      field_simp [hn0, hF_ne]; ring
    have hcs :=
      sq_sum_mul_le_sum_sq_mul_sum_sq (Finset.univ : Finset (Fin n × Fin n))
        (fun p => B p.1 p.2) (fun p => P p.1 p.2)
    rw [Fintype.sum_prod_type, hBP, Fintype.sum_prod_type, hB_norm,
      Fintype.sum_prod_type, hP_norm] at hcs
    have hw_nn : 0 ≤ ((n : ℝ) - 2) * ((2 / F) * (∑ i : Fin n, (w i) ^ 2)) :=
      mul_nonneg (by linarith)
        (mul_nonneg (div_nonneg zero_le_two (le_of_lt hF_pos))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hcs2 :
        (-S3 / F) ^ 2 ≤
          ((((n : ℝ) - 2) / (n : ℝ)) * F - S3 ^ 2 / F ^ 2) * ((n : ℝ) - 2) := by
      nlinarith [hcs, hw_nn]
    have hmul := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg F)
    have hlhs : F ^ 2 * (-S3 / F) ^ 2 = S3 ^ 2 := by field_simp [hF_ne]
    have hrhs :
        F ^ 2 * (((((n : ℝ) - 2) / (n : ℝ)) * F - S3 ^ 2 / F ^ 2) * ((n : ℝ) - 2)) =
          (((n : ℝ) - 2) ^ 2 / (n : ℝ)) * F ^ 3 - ((n : ℝ) - 2) * S3 ^ 2 := by
      field_simp [hn0, hF_ne]
    rw [hlhs, hrhs] at hmul
    have hcomb : ((n : ℝ) - 1) * S3 ^ 2 ≤ (((n : ℝ) - 2) ^ 2 / (n : ℝ)) * F ^ 3 := by
      linarith
    have hdiv := (le_div_iff₀' hn1_pos).mpr hcomb
    have hrw :
        ((((n : ℝ) - 2) ^ 2 / (n : ℝ)) * F ^ 3) / ((n : ℝ) - 1) =
          (((n : ℝ) - 2) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) * F ^ 3 := by
      field_simp [hn0, hn1]
    rwa [hrw] at hdiv


/-- **Pointwise 4-Jet of a Constant-Scalar-Curvature Minimal Hypersurface in `𝕊ⁿ⁺¹(1)`**:
encodes the principal curvatures `lam i`, first covariant derivatives `h3 i j k = h_{ijk}`,
and second covariant derivatives `h4 i j k l = h_{ijkl}` in a parallel-at-`p` principal
orthonormal frame of an immersed minimal hypersurface `X : Mⁿ → 𝕊ⁿ⁺¹(1)` with constant squared
norm `S = |h|²`, recording the Gauss–Codazzi–Ricci–Peng–Terng identities `(2.1)`, `(2.12)`,
and `(2.13)`. Note that Simons's Laplacian identity `∑_k h_{ijkk} = (n - S) λ_i δ_{ij}` is
**not** assumed as a structure field: it is proved below (`CSCMinimalHypersurfaceJet.simons_laplacian`)
from `ricci_comm`, `h4_symm_base`, `h4_symm_codazzi`, `minimal_covariant_second`, `minimal_trace`,
and `norm_sq` (and `peng_terng_grad_orth` and `peng_terng_fourth_norm` are themselves derived
without any principal-frame assumption from the general-frame 5-jet `GaussCodazziCSCMinimalJet` in
`GaussCodazziGeneralFrame5Jet.lean`). -/
structure CSCMinimalHypersurfaceJet (n : ℕ) (S : ℝ) where
  lam : Fin n → ℝ
  h3 : Fin n → Fin n → Fin n → ℝ
  h4 : Fin n → Fin n → Fin n → Fin n → ℝ
  minimal_trace : ∑ i : Fin n, lam i = 0
  norm_sq : ∑ i : Fin n, (lam i) ^ 2 = S
  codazzi_symm_left : ∀ i j k : Fin n, h3 i j k = h3 j i k
  codazzi_symm_right : ∀ i j k : Fin n, h3 i j k = h3 i k j
  h4_symm_base : ∀ i j k l : Fin n, h4 i j k l = h4 j i k l
  h4_symm_codazzi : ∀ i j k l : Fin n, h4 i j k l = h4 i k j l
  ricci_comm :
    ∀ i j k l : Fin n,
      h4 i j k l - h4 i j l k =
        (lam i - lam j) *
          (kroneckerReal i k * kroneckerReal j l - kroneckerReal i l * kroneckerReal j k) *
          (1 + lam i * lam j)
  minimal_covariant_first : ∀ k : Fin n, ∑ i : Fin n, h3 i i k = 0
  const_scalar_first : ∀ k : Fin n, ∑ i : Fin n, lam i * h3 i i k = 0
  minimal_covariant_second : ∀ k l : Fin n, ∑ i : Fin n, h4 i i k l = 0
  const_scalar_second :
    ∀ k l : Fin n,
      ∑ i : Fin n, lam i * h4 i i k l =
        -∑ i : Fin n, ∑ j : Fin n, h3 i j k * h3 i j l
  peng_terng_grad_orth :
    ∀ l : Fin n,
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, h3 i j k * h4 i j k l = 0
  peng_terng_fourth_norm :
    (n : ℝ) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (h4 i j k l) ^ 2) =
      (((2 * (n : ℝ) + 3) * (S - (n : ℝ)) - ((n : ℝ) + 3) * S) * (S - (n : ℝ)) * S) +
        3 * (n : ℝ) *
          ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (lam i) ^ 2 * (h3 i j k) ^ 2) -
            2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, lam i * lam j * (h3 i j k) ^ 2))

/-- **Simons Diagonal Laplacian Identity** derived directly from Gauss–Codazzi–Ricci commutation
(`ricci_comm`, `h4_symm_base`, `h4_symm_codazzi`), `minimal_covariant_second`, `minimal_trace`,
and `norm_sq` without assuming Simons's formula as a 4-jet field:
`∑_k h_{ijkk} = (n - S) λ_i δ_{ij}`. -/
theorem CSCMinimalHypersurfaceJet.simons_laplacian {n : ℕ} {S : ℝ}
    (J : CSCMinimalHypersurfaceJet n S) (i j : Fin n) :
    ∑ k : Fin n, J.h4 i j k k = ((n : ℝ) - S) * (J.lam i * kroneckerReal i j) := by
  have hpt :
      ∀ k : Fin n,
        J.h4 i j k k =
          J.h4 k k i j +
            kroneckerReal i j *
              (J.lam i - J.lam k + (J.lam i) ^ 2 * J.lam k - J.lam i * (J.lam k) ^ 2) := by
    intro k
    have h1 : J.h4 i j k k = J.h4 i k j k := J.h4_symm_codazzi i j k k
    have h2 : J.h4 i k k j = J.h4 k k i j := by
      rw [J.h4_symm_base i k k j, J.h4_symm_codazzi k i k j]
    have hrc := J.ricci_comm i k j k
    have hvan : (J.lam i - J.lam k) * (kroneckerReal i k * kroneckerReal k j) = 0 := by
      by_cases hik : i = k
      · subst hik; ring
      · simp [kroneckerReal, hik]
    rw [kroneckerReal_self] at hrc
    have hrc2 :
        J.h4 i k j k - J.h4 i k k j =
          kroneckerReal i j * ((J.lam i - J.lam k) * (1 + J.lam i * J.lam k)) := by
      linear_combination hrc - (1 + J.lam i * J.lam k) * hvan
    rw [h1, ← h2]
    linear_combination hrc2
  simp_rw [hpt]
  have hexp :
      (∑ k : Fin n,
          (J.h4 k k i j +
            kroneckerReal i j *
              (J.lam i - J.lam k + (J.lam i) ^ 2 * J.lam k - J.lam i * (J.lam k) ^ 2))) =
        (∑ k : Fin n, J.h4 k k i j) +
          kroneckerReal i j *
            ((∑ _ : Fin n, J.lam i) - (∑ k : Fin n, J.lam k) +
              (J.lam i) ^ 2 * (∑ k : Fin n, J.lam k) -
              J.lam i * (∑ k : Fin n, (J.lam k) ^ 2)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, J.minimal_covariant_second i j, J.minimal_trace, J.norm_sq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- First isoparametric witness: the totally geodesic equator `𝕊ⁿ(1) ⊂ 𝕊ⁿ⁺¹(1)` (`S = 0`). -/
def equatorJet (n : ℕ) : CSCMinimalHypersurfaceJet n 0 where
  lam := fun _ => 0
  h3 := fun _ _ _ => 0
  h4 := fun _ _ _ _ => 0
  minimal_trace := by simp
  norm_sq := by simp
  codazzi_symm_left := fun _ _ _ => rfl
  codazzi_symm_right := fun _ _ _ => rfl
  h4_symm_base := fun _ _ _ _ => rfl
  h4_symm_codazzi := fun _ _ _ _ => rfl
  ricci_comm := fun _ _ _ _ => by simp
  minimal_covariant_first := fun _ => by simp
  const_scalar_first := fun _ => by simp
  minimal_covariant_second := fun _ _ => by simp
  const_scalar_second := fun _ _ => by simp
  peng_terng_grad_orth := fun _ => by simp
  peng_terng_fourth_norm := by simp

/-- Second isoparametric witness: the symmetric minimal Clifford torus
`𝕊ᵐ(√(1/2)) × 𝕊ᵐ(√(1/2)) ⊂ 𝕊²ᵐ⁺¹(1)` (`n = 2 m`, `S = n`, parallel second fundamental form). -/
def cliffordSymmetricJet (m : ℕ) :
    CSCMinimalHypersurfaceJet (m + m) (((m + m : ℕ) : ℝ)) where
  lam := fun i => if i.val < m then 1 else -1
  h3 := fun _ _ _ => 0
  h4 := fun _ _ _ _ => 0
  minimal_trace := by
    have hsplit :
        (∑ i : Fin (m + m), (if i.val < m then (1 : ℝ) else -1)) =
          (∑ i : Fin m, (1 : ℝ)) + (∑ i : Fin m, (-1 : ℝ)) := by
      simpa [Nat.add_lt_add_iff_left] using
        (Fin.sum_univ_add (f := fun i : Fin (m + m) => if i.val < m then (1 : ℝ) else -1))
    rw [hsplit]
    simp
  norm_sq := by
    have hsq : ∀ i : Fin (m + m), (if i.val < m then (1 : ℝ) else -1) ^ 2 = 1 := by
      intro i
      split_ifs <;> norm_num
    simp_rw [hsq]
    simp
  codazzi_symm_left := fun _ _ _ => rfl
  codazzi_symm_right := fun _ _ _ => rfl
  h4_symm_base := fun _ _ _ _ => rfl
  h4_symm_codazzi := fun _ _ _ _ => rfl
  ricci_comm := by
    intro i j k l
    by_cases hij : (i.val < m) = (j.val < m)
    · have hlam :
          (if i.val < m then (1 : ℝ) else -1) = (if j.val < m then (1 : ℝ) else -1) := by
        by_cases hi : i.val < m
        · have hj : j.val < m := hij ▸ hi
          simp [hi, hj]
        · have hj : ¬ j.val < m := hij ▸ hi
          simp [hi, hj]
      simp [hlam]
    · by_cases hi : i.val < m
      · have hj : ¬ j.val < m := fun h => hij (by simp [hi, h])
        simp [hi, hj]
      · have hj : j.val < m := by
          by_contra h
          exact hij (by simp [hi, h])
        simp [hi, hj]
  minimal_covariant_first := fun _ => by simp
  const_scalar_first := fun _ => by simp
  minimal_covariant_second := fun _ _ => by simp
  const_scalar_second := fun _ _ => by simp
  peng_terng_grad_orth := fun _ => by simp
  peng_terng_fourth_norm := by simp

/-- Integer sign `-1, 0, 1` for the principal curvatures `(-r, 0, r)` of Cartan's three-dimensional
isoparametric minimal hypersurface `SO(3) / (ℤ₂ × ℤ₂) ⊂ 𝕊⁴(1)` (`n = 3`, `S = 2 n = 6`). -/
def cartanLamInt : Fin 3 → ℤ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- Integer indicator `1` when `{i, j, k} = {0, 1, 2}` and `0` otherwise. -/
def cartanH3Int (i j k : Fin 3) : ℤ :=
  if i ≠ j ∧ j ≠ k ∧ i ≠ k then 1 else 0

/-- Integer coefficient matrix for the fourth-order covariant derivative `h_{ijkl} = c_{ijkl} r`
of Cartan's isoparametric minimal hypersurface in `𝕊⁴(1)` (`n = 3`, `S = 6`). -/
def cartanH4Int : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => -2
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ => -2
  | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ => -2
  | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ => -2
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => -2
  | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => -2
  | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => -1
  | _, _, _, _ => 0

private def kroneckerInt (i j : Fin 3) : ℤ :=
  if i = j then 1 else 0

private def sum3Int (g : Fin 3 → ℤ) : ℤ :=
  g 0 + g 1 + g 2

private theorem sum3_cast (g : Fin 3 → ℤ) :
    (∑ i : Fin 3, (g i : ℝ)) = ((sum3Int g : ℤ) : ℝ) := by
  rw [Fin.sum_univ_three]
  unfold sum3Int
  push_cast
  rfl

private theorem cartan_int_checks :
    (sum3Int cartanLamInt = 0) ∧
    (sum3Int (fun i => (cartanLamInt i) ^ 2) = 2) ∧
    (∀ i j k : Fin 3, cartanH3Int i j k = cartanH3Int j i k) ∧
    (∀ i j k : Fin 3, cartanH3Int i j k = cartanH3Int i k j) ∧
    (∀ i j k l : Fin 3, cartanH4Int i j k l = cartanH4Int j i k l) ∧
    (∀ i j k l : Fin 3, cartanH4Int i j k l = cartanH4Int i k j l) ∧
    (∀ i j k l : Fin 3,
      cartanH4Int i j k l - cartanH4Int i j l k =
        (cartanLamInt i - cartanLamInt j) *
          (kroneckerInt i k * kroneckerInt j l - kroneckerInt i l * kroneckerInt j k) *
          (1 + 3 * cartanLamInt i * cartanLamInt j)) ∧
    (∀ k : Fin 3, sum3Int (fun i => cartanH3Int i i k) = 0) ∧
    (∀ k : Fin 3, sum3Int (fun i => cartanLamInt i * cartanH3Int i i k) = 0) ∧
    (∀ k l : Fin 3, sum3Int (fun i => cartanH4Int i i k l) = 0) ∧
    (∀ i j : Fin 3, sum3Int (fun k => cartanH4Int i j k k) = -3 * cartanLamInt i * kroneckerInt i j) ∧
    (∀ k l : Fin 3,
      sum3Int (fun i => cartanLamInt i * cartanH4Int i i k l) =
        -sum3Int (fun i => sum3Int (fun j => cartanH3Int i j k * cartanH3Int i j l))) ∧
    (∀ l : Fin 3,
      sum3Int (fun i => sum3Int (fun j => sum3Int (fun k => cartanH3Int i j k * cartanH4Int i j k l))) = 0) ∧
    (sum3Int (fun i => sum3Int (fun j => sum3Int (fun k => sum3Int (fun l => (cartanH4Int i j k l) ^ 2)))) = 54) ∧
    (sum3Int (fun i => sum3Int (fun j => sum3Int (fun k => (cartanLamInt i) ^ 2 * (cartanH3Int i j k) ^ 2))) = 4) ∧
    (sum3Int (fun i => sum3Int (fun j => sum3Int (fun k =>
      cartanLamInt i * cartanLamInt j * (cartanH3Int i j k) ^ 2))) = -2) := by
  decide

/-- Algebraic constructor for Cartan's homogeneous minimal hypersurface 4-jet from any `r` with
`r * r = 3`. -/
def cartanJetOfSq (r : ℝ) (hr : r * r = 3) : CSCMinimalHypersurfaceJet 3 6 :=
  let hc := cartan_int_checks
  have hr2 : r ^ 2 = 3 := by rw [sq, hr]
  have hkr : ∀ a b : Fin 3, (kroneckerInt a b : ℝ) = kroneckerReal a b := by
    intro a b; unfold kroneckerInt kroneckerReal; split_ifs <;> simp
  { lam := fun i => (cartanLamInt i : ℝ) * r
    h3 := fun i j k => (cartanH3Int i j k : ℝ) * r
    h4 := fun i j k l => (cartanH4Int i j k l : ℝ) * r
    minimal_trace := by
      rw [← Finset.sum_mul, sum3_cast]
      have h0 : ((sum3Int cartanLamInt : ℤ) : ℝ) = 0 := by exact_mod_cast hc.1
      rw [h0, zero_mul]
    norm_sq := by
      simp_rw [mul_pow, ← Finset.sum_mul, hr2]
      have hcast : (∑ i : Fin 3, ((cartanLamInt i : ℝ)) ^ 2) =
          ((sum3Int (fun i => (cartanLamInt i) ^ 2) : ℤ) : ℝ) := by
        simp only [Fin.sum_univ_three, sum3Int]
        push_cast; rfl
      rw [hcast]
      have h1 : ((sum3Int (fun i => (cartanLamInt i) ^ 2) : ℤ) : ℝ) = 2 := by exact_mod_cast hc.2.1
      rw [h1]; norm_num
    codazzi_symm_left := fun i j k => by rw [hc.2.2.1 i j k]
    codazzi_symm_right := fun i j k => by rw [hc.2.2.2.1 i j k]
    h4_symm_base := fun i j k l => by rw [hc.2.2.2.2.1 i j k l]
    h4_symm_codazzi := fun i j k l => by rw [hc.2.2.2.2.2.1 i j k l]
    ricci_comm := fun i j k l => by
      have hid :
          ((cartanH4Int i j k l : ℝ) - (cartanH4Int i j l k : ℝ)) =
            ((cartanLamInt i : ℝ) - (cartanLamInt j : ℝ)) *
              (kroneckerReal i k * kroneckerReal j l - kroneckerReal i l * kroneckerReal j k) *
              (1 + 3 * (cartanLamInt i : ℝ) * (cartanLamInt j : ℝ)) := by
        rw [← hkr i k, ← hkr j l, ← hkr i l, ← hkr j k]
        exact_mod_cast hc.2.2.2.2.2.2.1 i j k l
      calc
        (cartanH4Int i j k l : ℝ) * r - (cartanH4Int i j l k : ℝ) * r
            = ((cartanH4Int i j k l : ℝ) - (cartanH4Int i j l k : ℝ)) * r := by ring
        _ = ((cartanLamInt i : ℝ) - (cartanLamInt j : ℝ)) *
              (kroneckerReal i k * kroneckerReal j l - kroneckerReal i l * kroneckerReal j k) *
              (1 + 3 * (cartanLamInt i : ℝ) * (cartanLamInt j : ℝ)) * r := by rw [hid]
        _ = ((cartanLamInt i : ℝ) - (cartanLamInt j : ℝ)) *
              (kroneckerReal i k * kroneckerReal j l - kroneckerReal i l * kroneckerReal j k) *
              (1 + (r * r) * (cartanLamInt i : ℝ) * (cartanLamInt j : ℝ)) * r := by rw [hr]
        _ = ((cartanLamInt i : ℝ) * r - (cartanLamInt j : ℝ) * r) *
              (kroneckerReal i k * kroneckerReal j l - kroneckerReal i l * kroneckerReal j k) *
              (1 + ((cartanLamInt i : ℝ) * r) * ((cartanLamInt j : ℝ) * r)) := by ring
    minimal_covariant_first := fun k => by
      rw [← Finset.sum_mul, sum3_cast]
      have h0 : ((sum3Int (fun i => cartanH3Int i i k) : ℤ) : ℝ) = 0 := by
        exact_mod_cast hc.2.2.2.2.2.2.2.1 k
      rw [h0, zero_mul]
    const_scalar_first := fun k => by
      have hrew :
          (∑ i : Fin 3, ((cartanLamInt i : ℝ) * r) * ((cartanH3Int i i k : ℝ) * r)) =
            ((sum3Int (fun i => cartanLamInt i * cartanH3Int i i k) : ℤ) : ℝ) * (r * r) := by
        rw [← sum3_cast]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [hrew]
      have h0 : ((sum3Int (fun i => cartanLamInt i * cartanH3Int i i k) : ℤ) : ℝ) = 0 := by
        exact_mod_cast hc.2.2.2.2.2.2.2.2.1 k
      rw [h0, zero_mul]
    minimal_covariant_second := fun k l => by
      rw [← Finset.sum_mul, sum3_cast]
      have h0 : ((sum3Int (fun i => cartanH4Int i i k l) : ℤ) : ℝ) = 0 := by
        exact_mod_cast hc.2.2.2.2.2.2.2.2.2.1 k l
      rw [h0, zero_mul]
    const_scalar_second := fun k l => by
      have hl :
          (∑ i : Fin 3, ((cartanLamInt i : ℝ) * r) * ((cartanH4Int i i k l : ℝ) * r)) =
            ((sum3Int (fun i => cartanLamInt i * cartanH4Int i i k l) : ℤ) : ℝ) * (r * r) := by
        rw [← sum3_cast, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      have hr_sum :
          (∑ i : Fin 3, ∑ j : Fin 3,
              ((cartanH3Int i j k : ℝ) * r) * ((cartanH3Int i j l : ℝ) * r)) =
            ((sum3Int (fun i => sum3Int (fun j => cartanH3Int i j k * cartanH3Int i j l)) : ℤ) : ℝ) *
              (r * r) := by
        simp only [Fin.sum_univ_three, sum3Int]
        push_cast; ring
      have hid :
          ((sum3Int (fun i => cartanLamInt i * cartanH4Int i i k l) : ℤ) : ℝ) =
            -((sum3Int (fun i => sum3Int (fun j => cartanH3Int i j k * cartanH3Int i j l)) : ℤ) : ℝ) := by
        exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.1 k l
      rw [hl, hr_sum, hid]; ring
    peng_terng_grad_orth := fun l => by
      have hl :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              ((cartanH3Int i j k : ℝ) * r) * ((cartanH4Int i j k l : ℝ) * r)) =
            ((sum3Int (fun i => sum3Int (fun j => sum3Int (fun k =>
              cartanH3Int i j k * cartanH4Int i j k l))) : ℤ) : ℝ) * (r * r) := by
        simp only [Fin.sum_univ_three, sum3Int]
        push_cast; ring
      have h0 :
          ((sum3Int (fun i => sum3Int (fun j => sum3Int (fun k =>
              cartanH3Int i j k * cartanH4Int i j k l))) : ℤ) : ℝ) = 0 := by
        exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.1 l
      rw [hl, h0, zero_mul]
    peng_terng_fourth_norm := by
      have h4 :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              ((cartanH4Int i j k l : ℝ) * r) ^ 2) =
            ((sum3Int (fun i => sum3Int (fun j => sum3Int (fun k => sum3Int (fun l =>
              (cartanH4Int i j k l) ^ 2)))) : ℤ) : ℝ) * r ^ 2 := by
        simp only [Fin.sum_univ_three, sum3Int]
        push_cast; ring
      have hA :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              ((cartanLamInt i : ℝ) * r) ^ 2 * ((cartanH3Int i j k : ℝ) * r) ^ 2) =
            ((sum3Int (fun i => sum3Int (fun j => sum3Int (fun k =>
              (cartanLamInt i) ^ 2 * (cartanH3Int i j k) ^ 2))) : ℤ) : ℝ) * (r ^ 2 * r ^ 2) := by
        simp only [Fin.sum_univ_three, sum3Int]
        push_cast; ring
      have hB :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              ((cartanLamInt i : ℝ) * r) * ((cartanLamInt j : ℝ) * r) *
                ((cartanH3Int i j k : ℝ) * r) ^ 2) =
            ((sum3Int (fun i => sum3Int (fun j => sum3Int (fun k =>
              cartanLamInt i * cartanLamInt j * (cartanH3Int i j k) ^ 2))) : ℤ) : ℝ) *
              ((r * r) * r ^ 2) := by
        simp only [Fin.sum_univ_three, sum3Int]
        push_cast; ring
      have hv4 :
          ((sum3Int (fun i => sum3Int (fun j => sum3Int (fun k => sum3Int (fun l =>
              (cartanH4Int i j k l) ^ 2)))) : ℤ) : ℝ) = 54 := by
        exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hvA :
          ((sum3Int (fun i => sum3Int (fun j => sum3Int (fun k =>
              (cartanLamInt i) ^ 2 * (cartanH3Int i j k) ^ 2))) : ℤ) : ℝ) = 4 := by
        exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hvB :
          ((sum3Int (fun i => sum3Int (fun j => sum3Int (fun k =>
              cartanLamInt i * cartanLamInt j * (cartanH3Int i j k) ^ 2))) : ℤ) : ℝ) = -2 := by
        exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [h4, hA, hB, hv4, hvA, hvB, hr2, hr]
      norm_num }

/-- Third isoparametric witness: Cartan's homogeneous minimal hypersurface in `𝕊⁴(1)` achieving
Chern's second discrete value `S = 2 n = 6` at `n = 3`. -/
noncomputable def cartan3dJet : CSCMinimalHypersurfaceJet 3 6 :=
  cartanJetOfSq (Real.sqrt 3) (Real.mul_self_sqrt (by norm_num))

/-! ## Simons First Pinching Gap -/

/-- **Simons First-Gap Identity** on any `CSCMinimalHypersurfaceJet`:
`∑_{i,j,k} h_{ijk}² = S (S - n)`. -/
theorem sum_h3_sq_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.h3 i j k) ^ 2) = S * (S - (n : ℝ)) := by
  have h1 :
      ∑ k : Fin n, ∑ i : Fin n, J.lam i * J.h4 i i k k =
        -∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (J.h3 i j k) ^ 2 := by
    have hstep :
        (∑ k : Fin n, ∑ i : Fin n, J.lam i * J.h4 i i k k) =
          ∑ k : Fin n, (-∑ i : Fin n, ∑ j : Fin n, J.h3 i j k * J.h3 i j k) :=
      Finset.sum_congr rfl fun k _ => J.const_scalar_second k k
    rw [hstep, Finset.sum_neg_distrib]
    simp_rw [sq]
  have h2 :
      ∑ k : Fin n, ∑ i : Fin n, J.lam i * J.h4 i i k k = ((n : ℝ) - S) * S := by
    rw [Finset.sum_comm]
    have hinner :
        ∀ i : Fin n,
          (∑ k : Fin n, J.lam i * J.h4 i i k k) = ((n : ℝ) - S) * (J.lam i) ^ 2 := by
      intro i
      rw [← Finset.mul_sum, J.simons_laplacian i i]
      simp [kroneckerReal]
      ring
    calc
      (∑ i : Fin n, ∑ k : Fin n, J.lam i * J.h4 i i k k)
          = ∑ i : Fin n, ((n : ℝ) - S) * (J.lam i) ^ 2 :=
            Finset.sum_congr rfl fun i _ => hinner i
      _ = ((n : ℝ) - S) * ∑ i : Fin n, (J.lam i) ^ 2 := by rw [← Finset.mul_sum]
      _ = ((n : ℝ) - S) * S := by rw [J.norm_sq]
  have h3 :
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (J.h3 i j k) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.h3 i j k) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  linarith

/-- **Simons First Pinching Gap Theorem (`0 ≤ S ≤ n ⟹ S = 0 ∨ S = n`)**:
on any `CSCMinimalHypersurfaceJet n S`, `S ≤ n` forces `S = 0` or `S = n`. -/
theorem simons_first_gap_dichotomy {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hle : S ≤ (n : ℝ)) : S = 0 ∨ S = (n : ℝ) := by
  have hSnonneg : 0 ≤ S := by
    rw [← J.norm_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3_nonneg :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.h3 i j k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _
  rw [sum_h3_sq_eq J] at h3_nonneg
  have hprod : S * (S - (n : ℝ)) = 0 := by
    have hnonpos : S * (S - (n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hSnonneg (by linarith)
    linarith
  rcases mul_eq_zero.mp hprod with h0 | hn
  · exact Or.inl h0
  · exact Or.inr (by linarith)

/-! ## Principal-Frame Invariants and Sharpened General-`μ` Orthogonal Projection Bound -/

namespace CSCMinimalHypersurfaceJet

/-- Cubic trace `f₃ = ∑_i λ_i³`. -/
def f3 {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  ∑ i : Fin n, (J.lam i) ^ 3

/-- Quartic trace `f₄ = ∑_i λ_i⁴`. -/
def f4 {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  ∑ i : Fin n, (J.lam i) ^ 4

/-- Trace-free quadratic deviation vector `a_i = λ_i² - (f₃ / S) λ_i - S / n`. -/
noncomputable def aVec {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i : Fin n) : ℝ :=
  (J.lam i) ^ 2 - (J.f3 / S) * J.lam i - S / (n : ℝ)

/-- Squared norm `f = ∑_i a_i²` of the quadratic deviation vector `a`. -/
noncomputable def fDev {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  ∑ i : Fin n, (J.aVec i) ^ 2

/-- Normalized vector `φ_i = a_i / S`. -/
noncomputable def phiVec {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i : Fin n) : ℝ :=
  J.aVec i / S

/-- General-`μ` cubic auxiliary vector `q_{μ, i} = λ_i³ - μ (f₃ / S) λ_i²` (matching `b_{ii}` at
`μ = 7 / 5` and encoding `∇F = S ∑_i q_{μ_eff, i} h_{iik}` for any quartic potential). -/
noncomputable def qMuVec {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (μ : ℝ)
    (i : Fin n) : ℝ :=
  (J.lam i) ^ 3 - μ * (J.f3 / S) * (J.lam i) ^ 2

/-- Orthogonal projection `ψ_{μ}` of `q_{μ}` onto `span{𝟏, λ}⊥`. -/
noncomputable def psiMuVec {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (μ : ℝ)
    (i : Fin n) : ℝ :=
  J.qMuVec μ i -
    ((∑ j : Fin n, J.qMuVec μ j) / (n : ℝ)) -
    ((∑ j : Fin n, J.lam j * J.qMuVec μ j) / S) * J.lam i

/-- Squared Euclidean norm `|ψ_{μ}|²`. -/
noncomputable def psiMuSq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (μ : ℝ) : ℝ :=
  ∑ i : Fin n, (J.psiMuVec μ i) ^ 2

/-- Orthogonal projection `φ_{*,μ}` of `φ = a / S` onto `span{𝟏, λ, q_μ}⊥`. -/
noncomputable def phiStarMuVec {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (μ : ℝ)
    (i : Fin n) : ℝ :=
  if J.psiMuSq μ = 0 then
    J.phiVec i
  else
    J.phiVec i - ((∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) / J.psiMuSq μ) * J.psiMuVec μ i

/-- Squared Euclidean norm `|φ_{*,μ}|² = ∑_i (φ_{*,μ})_i²`. -/
noncomputable def phiStarMuSq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (μ : ℝ) : ℝ :=
  ∑ i : Fin n, (J.phiStarMuVec μ i) ^ 2

theorem fDev_nonneg {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : 0 ≤ J.fDev :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem phiStarMuSq_nonneg {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (μ : ℝ) :
    0 ≤ J.phiStarMuSq μ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_aVec_eq_zero {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (hn : 0 < n) :
    ∑ i : Fin n, J.aVec i = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  unfold aVec
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, J.norm_sq, J.minimal_trace,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]
  ring

theorem sum_lam_mul_aVec_eq_zero {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (hS : 0 < S) :
    ∑ i : Fin n, J.lam i * J.aVec i = 0 := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hcongr :
      (∑ i : Fin n, J.lam i * J.aVec i) =
        (∑ i : Fin n, (J.lam i) ^ 3) - (J.f3 / S) * (∑ i : Fin n, (J.lam i) ^ 2) -
          (S / (n : ℝ)) * (∑ i : Fin n, J.lam i) := by
    simp only [aVec, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hcongr, J.norm_sq, J.minimal_trace]
  unfold f3
  field_simp [hS0]
  ring

theorem fDev_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (hn : 0 < n) (hS : 0 < S) :
    J.fDev = J.f4 - J.f3 ^ 2 / S - S ^ 2 / (n : ℝ) := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hexp :
      J.fDev =
        (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) -
          (J.f3 / S) * (∑ i : Fin n, J.lam i * J.aVec i) -
          (S / (n : ℝ)) * (∑ i : Fin n, J.aVec i) := by
    unfold fDev
    simp only [sq (J.aVec _), ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold aVec
    ring
  rw [hexp, J.sum_lam_mul_aVec_eq_zero hS, J.sum_aVec_eq_zero hn]
  have hlam2 :
      (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) =
        J.f4 - (J.f3 / S) * J.f3 - (S / (n : ℝ)) * S := by
    have hsplit :
        (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) =
          (∑ i : Fin n, (J.lam i) ^ 4) -
            (J.f3 / S) * (∑ i : Fin n, (J.lam i) ^ 3) -
            (S / (n : ℝ)) * (∑ i : Fin n, (J.lam i) ^ 2) := by
      simp only [aVec, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, J.norm_sq]
    rfl
  rw [hlam2]
  field_simp [hS0, hn0]
  ring

theorem sum_phiVec_sq_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) :
    (∑ i : Fin n, (J.phiVec i) ^ 2) = J.fDev / S ^ 2 := by
  unfold phiVec fDev
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem phiStarMuSq_le {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (μ : ℝ) :
    J.phiStarMuSq μ ≤ J.fDev / S ^ 2 := by
  unfold phiStarMuSq phiStarMuVec
  by_cases hpsi : J.psiMuSq μ = 0
  · simp [hpsi, J.sum_phiVec_sq_eq]
  · simp only [hpsi, ↓reduceIte]
    set c := (∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) / J.psiMuSq μ
    have horth :
        (∑ i : Fin n, (J.phiVec i - c * J.psiMuVec μ i) ^ 2) =
          (∑ i : Fin n, (J.phiVec i) ^ 2) -
            (∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) ^ 2 / J.psiMuSq μ := by
      have hexp :
          (∑ i : Fin n, (J.phiVec i - c * J.psiMuVec μ i) ^ 2) =
            (∑ i : Fin n, (J.phiVec i) ^ 2) -
              2 * c * (∑ i : Fin n, J.phiVec i * J.psiMuVec μ i) +
              c ^ 2 * J.psiMuSq μ := by
        unfold psiMuSq
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) ?_
        · refine Finset.sum_congr rfl fun i _ => ?_; ring
        · refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [hexp]
      dsimp only [c]
      field_simp [hpsi]
      ring
    have hpos : 0 ≤ (∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) ^ 2 / J.psiMuSq μ :=
      div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [horth, J.sum_phiVec_sq_eq]
    linarith

theorem f3_sq_le_cube {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (hn : 0 < n)
    (hS : 0 < S) :
    J.f3 ^ 2 ≤ S ^ 3 := by
  have hcs :=
    sq_sum_mul_le_sum_sq_mul_sum_sq Finset.univ (fun i : Fin n => J.lam i)
      (fun i : Fin n => (J.lam i) ^ 2)
  have hlhs : (∑ i : Fin n, J.lam i * (J.lam i) ^ 2) = J.f3 := by
    unfold f3
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hrhs2 : (∑ i : Fin n, ((J.lam i) ^ 2) ^ 2) = J.f4 := by
    unfold f4
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hlhs, J.norm_sq, hrhs2] at hcs
  have hf4_le : J.f4 ≤ S ^ 2 := by
    have hnonneg :
        0 ≤ (∑ i : Fin n, (J.lam i) ^ 2) ^ 2 - ∑ i : Fin n, (J.lam i) ^ 4 := by
      have hsq :
          (∑ i : Fin n, (J.lam i) ^ 2) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n, (J.lam i) ^ 2 * (J.lam j) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      have hdiag :
          (∑ i : Fin n, (J.lam i) ^ 4) ≤
            ∑ i : Fin n, ∑ j : Fin n, (J.lam i) ^ 2 * (J.lam j) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hterm : (J.lam i) ^ 4 = (J.lam i) ^ 2 * (J.lam i) ^ 2 := by ring
        rw [hterm]
        exact Finset.single_le_sum (f := fun j : Fin n => (J.lam i) ^ 2 * (J.lam j) ^ 2)
          (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hi
      rw [hsq]
      linarith
    rw [J.norm_sq] at hnonneg
    unfold f4
    linarith
  have _ := hn
  nlinarith [hS]

/-! ### Projector-Trace Decomposition for Lemma 2.1 and General-`μ` Residual Bound -/

/-- Auxiliary cubic-deviation scalar `aTilde = (S / f) ∑_i λ_i a_i²` (`S^{3/2} a` in `(2.6)`). -/
noncomputable def aTilde {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  (S / J.fDev) * ∑ i : Fin n, J.lam i * (J.aVec i) ^ 2

/-- Auxiliary residual vector `bTilde_i = S λ_i a_i - f λ_i - aTilde a_i` (`S √(S f) b_i`). -/
noncomputable def bTilde {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i : Fin n) : ℝ :=
  S * J.lam i * J.aVec i - J.fDev * J.lam i - J.aTilde * J.aVec i

private theorem bTilde_orth {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (hf : 0 < J.fDev) :
    (∑ i : Fin n, J.bTilde i = 0) ∧
      (∑ i : Fin n, J.lam i * J.bTilde i = 0) ∧
      (∑ i : Fin n, J.aVec i * J.bTilde i = 0) := by
  have hf0 : J.fDev ≠ 0 := ne_of_gt hf
  have h1 : ∑ i : Fin n, J.bTilde i = 0 := by
    have hexp :
        (∑ i : Fin n, J.bTilde i) =
          S * (∑ i : Fin n, J.lam i * J.aVec i) -
            J.fDev * (∑ i : Fin n, J.lam i) -
            J.aTilde * (∑ i : Fin n, J.aVec i) := by
      unfold bTilde
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hexp, J.sum_lam_mul_aVec_eq_zero hS, J.minimal_trace, J.sum_aVec_eq_zero hn]
    ring
  have hlam2a : (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) = J.fDev := by
    have hsplit :
        (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) =
          J.fDev + (J.f3 / S) * (∑ i : Fin n, J.lam i * J.aVec i) +
            (S / (n : ℝ)) * (∑ i : Fin n, J.aVec i) := by
      unfold fDev
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold aVec
      ring
    rw [hsplit, J.sum_lam_mul_aVec_eq_zero hS, J.sum_aVec_eq_zero hn]
    ring
  have h2 : ∑ i : Fin n, J.lam i * J.bTilde i = 0 := by
    have hexp :
        (∑ i : Fin n, J.lam i * J.bTilde i) =
          S * (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) -
            J.fDev * (∑ i : Fin n, (J.lam i) ^ 2) -
            J.aTilde * (∑ i : Fin n, J.lam i * J.aVec i) := by
      unfold bTilde
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hexp, hlam2a, J.norm_sq, J.sum_lam_mul_aVec_eq_zero hS]
    ring
  have h3 : ∑ i : Fin n, J.aVec i * J.bTilde i = 0 := by
    have hexp :
        (∑ i : Fin n, J.aVec i * J.bTilde i) =
          S * (∑ i : Fin n, J.lam i * (J.aVec i) ^ 2) -
            J.fDev * (∑ i : Fin n, J.lam i * J.aVec i) -
            J.aTilde * J.fDev := by
      unfold bTilde fDev
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hexp, J.sum_lam_mul_aVec_eq_zero hS]
    unfold aTilde
    field_simp [hf0]
    ring
  exact ⟨h1, h2, h3⟩

/-- Exact residual decomposition `(2.8)` for `f > 0` and `n ≥ 4`:
`((1 - 2 / n) S³ - 2 S f - ((n - 1) / (n - 2)) f₃²) ≥ ((n - 2) / (n - 3)) (aTilde + f₃ / (n - 2))² + (2 / f) ∑_i bTilde_i²`. -/
theorem jacobi_residual_lower_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hS : 0 < S) (hf : 0 < J.fDev) :
    (((n : ℝ) - 2) / ((n : ℝ) - 3)) * (J.aTilde + J.f3 / ((n : ℝ) - 2)) ^ 2 +
        (2 / J.fDev) * (∑ i : Fin n, (J.bTilde i) ^ 2) ≤
      (1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev -
        (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2 := by
  have hn_pos : 0 < n := by omega
  have hn_gt3 : (3 : ℝ) < (n : ℝ) := by exact_mod_cast (show 3 < n by omega)
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hf0 : J.fDev ≠ 0 := ne_of_gt hf
  obtain ⟨hb1, hb2, hb3⟩ := J.bTilde_orth hn_pos hS hf
  -- Define the rank-(n - 3) orthogonal projector Q_{ij} onto span{1, lam, aVec}⊥
  let Q : Fin n → Fin n → ℝ := fun i j =>
    kroneckerReal i j - 1 / (n : ℝ) - (J.lam i * J.lam j) / S - (J.aVec i * J.aVec j) / J.fDev
  have hQ_symm : ∀ i j : Fin n, Q i j = Q j i := by
    intro i j
    dsimp only [Q]
    rw [kroneckerReal_comm]
    ring
  have hQ_one : ∀ i : Fin n, (∑ k : Fin n, Q i k) = 0 := by
    intro i
    have hexp :
        (∑ k : Fin n, Q i k) =
          (∑ k : Fin n, kroneckerReal i k) -
            (∑ _ : Fin n, (1 / (n : ℝ))) -
            (J.lam i / S) * (∑ k : Fin n, J.lam k) -
            (J.aVec i / J.fDev) * (∑ k : Fin n, J.aVec k) := by
      dsimp only [Q]
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hkr : (∑ k : Fin n, kroneckerReal i k) = 1 := by
      simpa using sum_kroneckerReal_mul i (fun _ => (1 : ℝ))
    rw [hexp, hkr, J.minimal_trace, J.sum_aVec_eq_zero hn_pos]
    simp [Finset.sum_const, nsmul_eq_mul, hn0]
  have hQ_lam : ∀ i : Fin n, (∑ k : Fin n, Q i k * J.lam k) = 0 := by
    intro i
    have hexp :
        (∑ k : Fin n, Q i k * J.lam k) =
          (∑ k : Fin n, kroneckerReal i k * J.lam k) -
            (1 / (n : ℝ)) * (∑ k : Fin n, J.lam k) -
            (J.lam i / S) * (∑ k : Fin n, (J.lam k) ^ 2) -
            (J.aVec i / J.fDev) * (∑ k : Fin n, J.lam k * J.aVec k) := by
      dsimp only [Q]
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [hexp, sum_kroneckerReal_mul, J.minimal_trace, J.norm_sq,
      J.sum_lam_mul_aVec_eq_zero hS]
    field_simp [hS0]
    ring
  have hQ_a : ∀ i : Fin n, (∑ k : Fin n, Q i k * J.aVec k) = 0 := by
    intro i
    have hexp :
        (∑ k : Fin n, Q i k * J.aVec k) =
          (∑ k : Fin n, kroneckerReal i k * J.aVec k) -
            (1 / (n : ℝ)) * (∑ k : Fin n, J.aVec k) -
            (J.lam i / S) * (∑ k : Fin n, J.lam k * J.aVec k) -
            (J.aVec i / J.fDev) * J.fDev := by
      dsimp only [Q]
      unfold fDev
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [hexp, sum_kroneckerReal_mul, J.sum_aVec_eq_zero hn_pos,
      J.sum_lam_mul_aVec_eq_zero hS]
    field_simp [hf0]
    ring
  have hQ_idem : ∀ i j : Fin n, (∑ k : Fin n, Q i k * Q k j) = Q i j := by
    intro i j
    have hexp :
        (∑ k : Fin n, Q i k * Q k j) =
          (∑ k : Fin n, Q i k * kroneckerReal k j) -
            (1 / (n : ℝ)) * (∑ k : Fin n, Q i k) -
            (J.lam j / S) * (∑ k : Fin n, Q i k * J.lam k) -
            (J.aVec j / J.fDev) * (∑ k : Fin n, Q i k * J.aVec k) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Q]
      ring
    rw [hexp, sum_mul_kroneckerReal, hQ_one i, hQ_lam i, hQ_a i]
    ring
  have hQ_tr : (∑ i : Fin n, Q i i) = (n : ℝ) - 3 := by
    have hexp :
        (∑ i : Fin n, Q i i) =
          (∑ _ : Fin n, (1 : ℝ)) - (∑ _ : Fin n, (1 / (n : ℝ))) -
            (1 / S) * (∑ i : Fin n, (J.lam i) ^ 2) -
            (1 / J.fDev) * J.fDev := by
      dsimp only [Q]
      rw [show J.fDev = ∑ i : Fin n, (J.aVec i) ^ 2 by rfl]
      simp only [kroneckerReal_self, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, J.norm_sq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0, hS0, hf0]
    ring
  have hQ_norm : (∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2) = (n : ℝ) - 3 := by
    have hrow : ∀ i : Fin n, (∑ j : Fin n, (Q i j) ^ 2) = Q i i := by
      intro i
      calc
        (∑ j : Fin n, (Q i j) ^ 2) = ∑ j : Fin n, Q i j * Q j i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hQ_symm j i, sq]
        _ = Q i i := hQ_idem i i
    simp_rw [hrow, hQ_tr]
  -- Evaluate Q (lam * v) on the orthogonal basis {1, lam, aVec} and compressed block C_{ij}
  have hQ_lam_sq : ∀ i : Fin n, (∑ k : Fin n, Q i k * (J.lam k) ^ 2) = 0 := by
    intro i
    have hsub :
        (∑ k : Fin n, Q i k * (J.lam k) ^ 2) =
          (∑ k : Fin n, Q i k * J.aVec k) +
            (J.f3 / S) * (∑ k : Fin n, Q i k * J.lam k) +
            (S / (n : ℝ)) * (∑ k : Fin n, Q i k) := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold aVec
      ring
    rw [hsub, hQ_a i, hQ_lam i, hQ_one i]
    ring
  have hQ_bTilde : ∀ i : Fin n, (∑ k : Fin n, Q i k * J.bTilde k) = J.bTilde i := by
    intro i
    have hexp :
        (∑ k : Fin n, Q i k * J.bTilde k) =
          (∑ k : Fin n, kroneckerReal i k * J.bTilde k) -
            (1 / (n : ℝ)) * (∑ k : Fin n, J.bTilde k) -
            (J.lam i / S) * (∑ k : Fin n, J.lam k * J.bTilde k) -
            (J.aVec i / J.fDev) * (∑ k : Fin n, J.aVec k * J.bTilde k) := by
      dsimp only [Q]
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [hexp, sum_kroneckerReal_mul, hb1, hb2, hb3]
    ring
  have hQ_lam_a : ∀ i : Fin n, (∑ k : Fin n, Q i k * (J.lam k * J.aVec k)) = J.bTilde i / S := by
    intro i
    have hsub :
        (∑ k : Fin n, Q i k * (J.lam k * J.aVec k)) =
          (1 / S) * (∑ k : Fin n, Q i k * J.bTilde k) +
            (J.fDev / S) * (∑ k : Fin n, Q i k * J.lam k) +
            (J.aTilde / S) * (∑ k : Fin n, Q i k * J.aVec k) := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold bTilde
      field_simp [hS0]
      ring
    rw [hsub, hQ_bTilde i, hQ_lam i, hQ_a i]
    ring
  -- Define C_{ij} = (Q * diag(lam) * Q)_{ij} = ∑_k J.lam k * Q i k * Q k j
  let C : Fin n → Fin n → ℝ := fun i j => ∑ k : Fin n, J.lam k * Q i k * Q k j
  have hC_explicit :
      ∀ i j : Fin n,
        C i j =
          Q i j * J.lam j - (J.bTilde i * J.aVec j) / (S * J.fDev) := by
    intro i j
    dsimp only [C]
    have hexp :
        (∑ k : Fin n, J.lam k * Q i k * Q k j) =
          (∑ k : Fin n, (Q i k * J.lam k) * kroneckerReal k j) -
            (1 / (n : ℝ)) * (∑ k : Fin n, Q i k * J.lam k) -
            (J.lam j / S) * (∑ k : Fin n, Q i k * (J.lam k) ^ 2) -
            (J.aVec j / J.fDev) * (∑ k : Fin n, Q i k * (J.lam k * J.aVec k)) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Q]
      ring
    rw [hexp, sum_mul_kroneckerReal, hQ_lam i, hQ_lam_sq i, hQ_lam_a i]
    field_simp [hS0, hf0]
    ring
  -- Trace of C: ∑_i C_{ii} = -(f₃ + aTilde) / S
  have hC_trace : (∑ i : Fin n, C i i) = -(J.f3 + J.aTilde) / S := by
    have hstep1 :
        (∑ i : Fin n, C i i) =
          (∑ i : Fin n, Q i i * J.lam i) -
            (1 / (S * J.fDev)) * (∑ i : Fin n, J.aVec i * J.bTilde i) := by
      simp_rw [hC_explicit]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
      ring
    rw [hstep1, hb3]
    have hstep2 :
        (∑ i : Fin n, Q i i * J.lam i) =
          (∑ i : Fin n, J.lam i) -
            (1 / (n : ℝ)) * (∑ i : Fin n, J.lam i) -
            (1 / S) * J.f3 -
            (1 / J.fDev) * (∑ i : Fin n, J.lam i * (J.aVec i) ^ 2) := by
      dsimp only [Q]
      unfold f3
      simp only [kroneckerReal_self, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hstep2, J.minimal_trace]
    have haT : (1 / J.fDev) * (∑ i : Fin n, J.lam i * (J.aVec i) ^ 2) = J.aTilde / S := by
      unfold aTilde
      field_simp [hS0, hf0]
    rw [haT]
    field_simp [hS0]
    ring
  -- Frobenius norm of C: ∑_{i,j} C_{ij}² = S - 2 S / n - f₃² / S² - 2 f / S - aTilde² / S² - 2 |bTilde|² / (S² f)
  have hC_norm :
      (∑ i : Fin n, ∑ j : Fin n, (C i j) ^ 2) =
        S - 2 * S / (n : ℝ) - J.f3 ^ 2 / S ^ 2 - 2 * J.fDev / S -
          J.aTilde ^ 2 / S ^ 2 - 2 * (∑ i : Fin n, (J.bTilde i) ^ 2) / (S ^ 2 * J.fDev) := by
    have hrow :
        ∀ i : Fin n,
          (∑ j : Fin n, (C i j) ^ 2) =
            (∑ j : Fin n, (Q i j) ^ 2 * (J.lam j) ^ 2) - (J.bTilde i) ^ 2 / (S ^ 2 * J.fDev) := by
      intro i
      simp_rw [hC_explicit]
      have hexp :
          (∑ j : Fin n, (Q i j * J.lam j - (J.bTilde i * J.aVec j) / (S * J.fDev)) ^ 2) =
            (∑ j : Fin n, (Q i j) ^ 2 * (J.lam j) ^ 2) -
              (2 * J.bTilde i / (S * J.fDev)) * (∑ j : Fin n, Q i j * (J.lam j * J.aVec j)) +
              ((J.bTilde i) ^ 2 / (S ^ 2 * J.fDev ^ 2)) * J.fDev := by
        have hfd_sum :
            ((J.bTilde i) ^ 2 / (S ^ 2 * J.fDev ^ 2)) * J.fDev =
              ∑ j : Fin n, ((J.bTilde i) ^ 2 / (S ^ 2 * J.fDev ^ 2)) * (J.aVec j) ^ 2 := by
          rw [← Finset.mul_sum]; rfl
        rw [hfd_sum]
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, hQ_lam_a i]
      field_simp [hS0, hf0]
      ring
    simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.sum_div]
    -- Compute ∑_j (lam j)² * (∑_i (Q i j)²) = ∑_j (lam j)² * Q j j
    have hcol :
        (∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2 * (J.lam j) ^ 2) =
          ∑ j : Fin n, (J.lam j) ^ 2 * Q j j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      have hqcol : (∑ i : Fin n, (Q i j) ^ 2) = Q j j := by
        calc
          (∑ i : Fin n, (Q i j) ^ 2) = ∑ i : Fin n, Q j i * Q i j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hQ_symm i j, sq]
          _ = Q j j := hQ_idem j j
      rw [hqcol]
      ring
    rw [hcol]
    have hlam2Q :
        (∑ j : Fin n, (J.lam j) ^ 2 * Q j j) =
          S - (S / (n : ℝ)) - (J.f4 / S) -
            (1 / J.fDev) * (∑ j : Fin n, (J.lam j) ^ 2 * (J.aVec j) ^ 2) := by
      have hsplit :
          (∑ j : Fin n, (J.lam j) ^ 2 * Q j j) =
            (∑ j : Fin n, (J.lam j) ^ 2) -
              (1 / (n : ℝ)) * (∑ j : Fin n, (J.lam j) ^ 2) -
              (1 / S) * J.f4 -
              (1 / J.fDev) * (∑ j : Fin n, (J.lam j) ^ 2 * (J.aVec j) ^ 2) := by
        dsimp only [Q]
        unfold f4
        simp only [kroneckerReal_self, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, J.norm_sq]
      ring
    -- Express ∑_j (lam j)² * (aVec j)² via fDev, f3, aTilde, and bTilde²!
    have hlam2a2 :
        (∑ j : Fin n, (J.lam j) ^ 2 * (J.aVec j) ^ 2) =
          (1 / S ^ 2) * (∑ j : Fin n, (J.bTilde j) ^ 2) +
            (J.fDev ^ 2 / S) + (J.aTilde ^ 2 * J.fDev / S ^ 2) := by
      have hexpB :
          (∑ j : Fin n, (J.bTilde j) ^ 2) =
            S ^ 2 * (∑ j : Fin n, (J.lam j) ^ 2 * (J.aVec j) ^ 2) -
              J.fDev ^ 2 * S - J.aTilde ^ 2 * J.fDev := by
        have h1 :
            (∑ j : Fin n, (J.bTilde j) ^ 2) =
              S * (∑ j : Fin n, J.lam j * J.aVec j * J.bTilde j) -
                J.fDev * (∑ j : Fin n, J.lam j * J.bTilde j) -
                J.aTilde * (∑ j : Fin n, J.aVec j * J.bTilde j) := by
          simp only [sq (J.bTilde _), ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs => rw [show J.bTilde j * J.bTilde j =
            (S * J.lam j * J.aVec j - J.fDev * J.lam j - J.aTilde * J.aVec j) * J.bTilde j by
              unfold bTilde; rfl]
          ring
        rw [h1, hb2, hb3]
        have hlam2a : (∑ j : Fin n, (J.lam j) ^ 2 * J.aVec j) = J.fDev := by
          have hs :
              (∑ j : Fin n, (J.lam j) ^ 2 * J.aVec j) =
                J.fDev + (J.f3 / S) * (∑ j : Fin n, J.lam j * J.aVec j) +
                  (S / (n : ℝ)) * (∑ j : Fin n, J.aVec j) := by
            unfold fDev
            simp only [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_; unfold aVec; ring
          rw [hs, J.sum_lam_mul_aVec_eq_zero hS, J.sum_aVec_eq_zero hn_pos]; ring
        have h2 :
            (∑ j : Fin n, J.lam j * J.aVec j * J.bTilde j) =
              S * (∑ j : Fin n, (J.lam j) ^ 2 * (J.aVec j) ^ 2) -
                J.fDev * (∑ j : Fin n, (J.lam j) ^ 2 * J.aVec j) -
                J.aTilde * (∑ j : Fin n, J.lam j * (J.aVec j) ^ 2) := by
          unfold bTilde
          simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_; ring
        rw [h2, hlam2a]
        have haT : (∑ j : Fin n, J.lam j * (J.aVec j) ^ 2) = (J.fDev / S) * J.aTilde := by
          unfold aTilde; field_simp [hS0, hf0]
        rw [haT]
        field_simp [hS0]
        ring
      rw [hexpB]
      field_simp [hS0]
      ring
    have hf4_eq : J.f4 = J.fDev + J.f3 ^ 2 / S + S ^ 2 / (n : ℝ) := by
      have hfd := J.fDev_eq hn_pos hS
      linarith
    rw [hlam2Q, hlam2a2, hf4_eq]
    field_simp [hn0, hS0, hf0]
    ring
  -- Now apply Cauchy–Schwarz on Fin n × Fin n between C_{ij} and Q_{ij}:
  -- ∑_{i,j} C_{ij} * Q_{ij} = ∑_i C_{ii}, so (∑_i C_{ii})² ≤ (n - 3) * ∑_{i,j} C_{ij}²!
  have hCQ :
      (∑ i : Fin n, ∑ j : Fin n, C i j * Q i j) = ∑ i : Fin n, C i i := by
    have hrow : ∀ i : Fin n, (∑ j : Fin n, C i j * Q i j) = C i i := by
      intro i
      dsimp only [C]
      calc
        (∑ j : Fin n, (∑ k : Fin n, J.lam k * Q i k * Q k j) * Q i j)
            = ∑ k : Fin n, J.lam k * Q i k * (∑ j : Fin n, Q k j * Q j i) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hQ_symm i j]
              ring
        _ = ∑ k : Fin n, J.lam k * Q i k * Q k i := by
              refine Finset.sum_congr rfl fun k _ => by rw [hQ_idem k i]
    simp_rw [hrow]
  have hcs_prod :=
    sq_sum_mul_le_sum_sq_mul_sum_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun p => C p.1 p.2) (fun p => Q p.1 p.2)
  have hsum_prod_CQ :
      (∑ p : Fin n × Fin n, C p.1 p.2 * Q p.1 p.2) = ∑ i : Fin n, C i i := by
    rw [Fintype.sum_prod_type, hCQ]
  have hsum_prod_C2 :
      (∑ p : Fin n × Fin n, (C p.1 p.2) ^ 2) = ∑ i : Fin n, ∑ j : Fin n, (C i j) ^ 2 :=
    Fintype.sum_prod_type _
  have hsum_prod_Q2 :
      (∑ p : Fin n × Fin n, (Q p.1 p.2) ^ 2) = (n : ℝ) - 3 := by
    rw [Fintype.sum_prod_type, hQ_norm]
  rw [hsum_prod_CQ, hsum_prod_C2, hsum_prod_Q2, hC_trace] at hcs_prod
  have hn3_pos : 0 < (n : ℝ) - 3 := by linarith
  have hC_lb :
      (J.f3 + J.aTilde) ^ 2 / (S ^ 2 * ((n : ℝ) - 3)) ≤
        ∑ i : Fin n, ∑ j : Fin n, (C i j) ^ 2 := by
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hS) hn3_pos)]
    have hrew :
        (-(J.f3 + J.aTilde) / S) ^ 2 * S ^ 2 = (J.f3 + J.aTilde) ^ 2 := by
      field_simp [hS0]
    nlinarith [hcs_prod, sq_pos_of_pos hS, hrew]
  rw [hC_norm] at hC_lb
  -- Multiply both sides by S³ > 0 and rearrange using the exact identity (2.8)!
  have hId :
      S ^ 3 * (S - 2 * S / (n : ℝ) - J.f3 ^ 2 / S ^ 2 - 2 * J.fDev / S -
          J.aTilde ^ 2 / S ^ 2 - 2 * (∑ i : Fin n, (J.bTilde i) ^ 2) / (S ^ 2 * J.fDev) -
          (J.f3 + J.aTilde) ^ 2 / (S ^ 2 * ((n : ℝ) - 3))) =
        S * (((1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev -
            (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2) -
          ((((n : ℝ) - 2) / ((n : ℝ) - 3)) * (J.aTilde + J.f3 / ((n : ℝ) - 2)) ^ 2 +
            (2 / J.fDev) * (∑ i : Fin n, (J.bTilde i) ^ 2))) := by
    field_simp [hn0, hn2, hn3, hS0, hf0]
    ring
  have hnonneg : 0 ≤ S ^ 3 * (S - 2 * S / (n : ℝ) - J.f3 ^ 2 / S ^ 2 - 2 * J.fDev / S -
      J.aTilde ^ 2 / S ^ 2 - 2 * (∑ i : Fin n, (J.bTilde i) ^ 2) / (S ^ 2 * J.fDev) -
      (J.f3 + J.aTilde) ^ 2 / (S ^ 2 * ((n : ℝ) - 3))) :=
    mul_nonneg (pow_nonneg (le_of_lt hS) 3) (by linarith)
  rw [hId] at hnonneg
  have hdiff :
      0 ≤ ((1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev -
            (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2) -
          ((((n : ℝ) - 2) / ((n : ℝ) - 3)) * (J.aTilde + J.f3 / ((n : ℝ) - 2)) ^ 2 +
            (2 / J.fDev) * (∑ i : Fin n, (J.bTilde i) ^ 2)) :=
    nonneg_of_mul_nonneg_right hnonneg hS
  linarith

/-- **Jacobi Four-Block Trace Inequality (Lemma 2.1 `(2.4)`)**:
for every `CSCMinimalHypersurfaceJet n S` with `n ≥ 4` and `S > 0`,
`2 S f + ((n - 1) / (n - 2)) f₃² ≤ (1 - 2 / n) S³`. -/
theorem jacobi_four_block_trace_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hS : 0 < S) :
    2 * S * J.fDev + (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2 ≤
      (1 - 2 / (n : ℝ)) * S ^ 3 := by
  have hn_pos : 0 < n := by omega
  have hn_gt3 : (3 : ℝ) < (n : ℝ) := by exact_mod_cast (show 3 < n by omega)
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := ne_of_gt hn2_pos
  have hS0 : S ≠ 0 := ne_of_gt hS
  rcases eq_or_lt_of_le J.fDev_nonneg with hf_zero | hf_pos
  · -- Case `f = 0`: every `aVec i = 0`, so `(lam i)² = (f3 / S) * lam i + S / n`.
    have ha_zero : ∀ i : Fin n, J.aVec i = 0 := by
      intro i
      have hle : (J.aVec i) ^ 2 ≤ J.fDev :=
        Finset.single_le_sum (fun j _ => sq_nonneg (J.aVec j)) (Finset.mem_univ i)
      have hsq0 : (J.aVec i) ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    -- Rank-(n - 2) projector P₂ = I - (1 / n) 1 1ᵀ - (1 / S) lam lamᵀ
    let P2 : Fin n → Fin n → ℝ := fun i j =>
      kroneckerReal i j - 1 / (n : ℝ) - (J.lam i * J.lam j) / S
    let C2 : Fin n → Fin n → ℝ := fun i j => P2 i j * J.lam j
    have hP_symm : ∀ i j : Fin n, P2 i j = P2 j i := by
      intro i j; dsimp only [P2]; rw [kroneckerReal_comm]; ring
    have hP_idem : ∀ i j : Fin n, (∑ k : Fin n, P2 i k * P2 k j) = P2 i j := by
      intro i j
      have hexp :
          (∑ k : Fin n, P2 i k * P2 k j) =
            (∑ k : Fin n, P2 i k * kroneckerReal k j) -
              (1 / (n : ℝ)) * (∑ k : Fin n, P2 i k) -
              (J.lam j / S) * (∑ k : Fin n, P2 i k * J.lam k) := by
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [P2]; ring
      have hP1 : (∑ k : Fin n, P2 i k) = 0 := by
        have hx :
            (∑ k : Fin n, P2 i k) =
              (∑ k : Fin n, kroneckerReal i k) -
                (∑ _ : Fin n, (1 / (n : ℝ))) -
                (J.lam i / S) * (∑ k : Fin n, J.lam k) := by
          dsimp only [P2]
          simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        have hkr : (∑ k : Fin n, kroneckerReal i k) = 1 := by
          simpa using sum_kroneckerReal_mul i (fun _ => (1 : ℝ))
        rw [hx, hkr, J.minimal_trace]; simp [Finset.sum_const, nsmul_eq_mul, hn0]
      have hPlam : (∑ k : Fin n, P2 i k * J.lam k) = 0 := by
        have hx :
            (∑ k : Fin n, P2 i k * J.lam k) =
              (∑ k : Fin n, kroneckerReal i k * J.lam k) -
                (1 / (n : ℝ)) * (∑ k : Fin n, J.lam k) -
                (J.lam i / S) * (∑ k : Fin n, (J.lam k) ^ 2) := by
          dsimp only [P2]
          simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_; ring
        rw [hx, sum_kroneckerReal_mul, J.minimal_trace, J.norm_sq]
        field_simp [hS0]; ring
      rw [hexp, sum_mul_kroneckerReal, hP1, hPlam]; ring
    have hP_norm : (∑ i : Fin n, ∑ j : Fin n, (P2 i j) ^ 2) = (n : ℝ) - 2 := by
      have hrow : ∀ i : Fin n, (∑ j : Fin n, (P2 i j) ^ 2) = P2 i i := by
        intro i
        calc
          (∑ j : Fin n, (P2 i j) ^ 2) = ∑ j : Fin n, P2 i j * P2 j i := by
            refine Finset.sum_congr rfl fun j _ => by rw [hP_symm j i, sq]
          _ = P2 i i := hP_idem i i
      simp_rw [hrow]
      have hx :
          (∑ i : Fin n, P2 i i) =
            (∑ _ : Fin n, (1 : ℝ)) - (∑ _ : Fin n, (1 / (n : ℝ))) -
              (1 / S) * (∑ i : Fin n, (J.lam i) ^ 2) := by
        dsimp only [P2]
        simp only [kroneckerReal_self, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hx, J.norm_sq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn0, hS0]; ring
    -- Since aVec j = 0, C2 = P2 * diag(lam) * P2, i.e., ∑_{i,j} C2_{ij} P2_{ij} = ∑_i C2_{ii} = -f₃ / S
    have hCP : (∑ i : Fin n, ∑ j : Fin n, C2 i j * P2 i j) = -J.f3 / S := by
      have hcol :
          (∑ i : Fin n, ∑ j : Fin n, C2 i j * P2 i j) = ∑ j : Fin n, P2 j j * J.lam j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [C2]
        have hr :
            (∑ i : Fin n, P2 i j * J.lam j * P2 i j) =
              (∑ i : Fin n, P2 j i * P2 i j) * J.lam j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hP_symm i j]; ring
        rw [hr, hP_idem j j]
      rw [hcol]
      dsimp only [P2]
      unfold f3
      have hx :
          (∑ j : Fin n, (1 - 1 / (n : ℝ) - J.lam j * J.lam j / S) * J.lam j) =
            (1 - 1 / (n : ℝ)) * (∑ j : Fin n, J.lam j) -
              (1 / S) * (∑ j : Fin n, (J.lam j) ^ 3) := by
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      simp only [kroneckerReal_self]
      rw [hx, J.minimal_trace]
      ring
    have hC_norm :
        (∑ i : Fin n, ∑ j : Fin n, (C2 i j) ^ 2) =
          S - 2 * S / (n : ℝ) - J.f3 ^ 2 / S ^ 2 := by
      have hcol :
          (∑ i : Fin n, ∑ j : Fin n, (C2 i j) ^ 2) =
            ∑ j : Fin n, (J.lam j) ^ 2 * P2 j j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [C2]
        have hr :
            (∑ i : Fin n, (P2 i j * J.lam j) ^ 2) =
              (J.lam j) ^ 2 * (∑ i : Fin n, P2 j i * P2 i j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hP_symm i j]; ring
        rw [hr, hP_idem j j]
      rw [hcol]
      have hf4_z : J.f4 = J.f3 ^ 2 / S + S ^ 2 / (n : ℝ) := by
        have hfd := J.fDev_eq hn_pos hS
        linarith [hf_zero]
      have hx :
          (∑ j : Fin n, (J.lam j) ^ 2 * P2 j j) =
            S - (S / (n : ℝ)) - J.f4 / S := by
        have hsplit :
            (∑ j : Fin n, (J.lam j) ^ 2 * P2 j j) =
              (∑ j : Fin n, (J.lam j) ^ 2) -
                (1 / (n : ℝ)) * (∑ j : Fin n, (J.lam j) ^ 2) -
                (1 / S) * J.f4 := by
          dsimp only [P2]
          unfold f4
          simp only [kroneckerReal_self, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit, J.norm_sq]
        ring
      rw [hx, hf4_z]
      field_simp [hn0, hS0]; ring
    have hcs :=
      sq_sum_mul_le_sum_sq_mul_sum_sq (Finset.univ : Finset (Fin n × Fin n))
        (fun p => C2 p.1 p.2) (fun p => P2 p.1 p.2)
    rw [Fintype.sum_prod_type, hCP, Fintype.sum_prod_type, hC_norm,
      Fintype.sum_prod_type, hP_norm] at hcs
    rw [← hf_zero]
    have hId :
        S ^ 3 * (((S - 2 * S / (n : ℝ) - J.f3 ^ 2 / S ^ 2) * ((n : ℝ) - 2)) -
            (-J.f3 / S) ^ 2) =
          S * ((n : ℝ) - 2) *
            ((1 - 2 / (n : ℝ)) * S ^ 3 - (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2) := by
      field_simp [hn0, hn2, hS0]; ring
    have hnonneg :
        0 ≤ S ^ 3 * (((S - 2 * S / (n : ℝ) - J.f3 ^ 2 / S ^ 2) * ((n : ℝ) - 2)) -
            (-J.f3 / S) ^ 2) :=
      mul_nonneg (pow_nonneg (le_of_lt hS) 3) (by linarith)
    rw [hId] at hnonneg
    have hpos_fac : 0 < S * ((n : ℝ) - 2) := mul_pos hS hn2_pos
    have hfin := nonneg_of_mul_nonneg_right hnonneg hpos_fac
    linarith
  · -- Case `f > 0`: follows immediately from `jacobi_residual_lower_bound`
    have hres := J.jacobi_residual_lower_bound hn hS hf_pos
    have h1 :
        0 ≤ (((n : ℝ) - 2) / ((n : ℝ) - 3)) * (J.aTilde + J.f3 / ((n : ℝ) - 2)) ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have h2 : 0 ≤ (2 / J.fDev) * (∑ i : Fin n, (J.bTilde i) ^ 2) :=
      mul_nonneg (div_nonneg (by norm_num) (le_of_lt hf_pos))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith

/-- Explicit decomposition of `ψ_μ` into its `aVec` and `bTilde` components:
`S ψ_{μ, i} = (aTilde + (1 - μ) f₃) a_i + bTilde_i`. -/
theorem mul_psiMuVec_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (hf : 0 < J.fDev) (μ : ℝ) (i : Fin n) :
    S * J.psiMuVec μ i = (J.aTilde + (1 - μ) * J.f3) * J.aVec i + J.bTilde i := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hS0 : S ≠ 0 := ne_of_gt hS
  obtain ⟨hb1, hb2, _⟩ := J.bTilde_orth hn hS hf
  -- Pointwise identity for S * q_{μ, j}:
  have hSq :
      ∀ j : Fin n,
        S * J.qMuVec μ j =
          ((1 - μ) * J.f3 * S / (n : ℝ)) +
            (J.fDev + (1 - μ) * J.f3 ^ 2 / S + S ^ 2 / (n : ℝ)) * J.lam j +
            (J.aTilde + (1 - μ) * J.f3) * J.aVec j +
            J.bTilde j := by
    intro j
    unfold qMuVec bTilde
    have ha : (J.lam j) ^ 2 = J.aVec j + (J.f3 / S) * J.lam j + S / (n : ℝ) := by
      unfold aVec; ring
    calc
      S * ((J.lam j) ^ 3 - μ * (J.f3 / S) * (J.lam j) ^ 2)
          = S * J.lam j * (J.lam j) ^ 2 - μ * J.f3 * (J.lam j) ^ 2 := by
              field_simp [hS0]
      _ = S * J.lam j * (J.aVec j + (J.f3 / S) * J.lam j + S / (n : ℝ)) -
            μ * J.f3 * (J.aVec j + (J.f3 / S) * J.lam j + S / (n : ℝ)) := by
              rw [ha]
      _ = S * J.lam j * J.aVec j + J.f3 * (J.lam j) ^ 2 + (S ^ 2 / (n : ℝ)) * J.lam j -
            μ * J.f3 * (J.aVec j + (J.f3 / S) * J.lam j + S / (n : ℝ)) := by
              field_simp [hS0, hn0]
      _ = S * J.lam j * J.aVec j +
            J.f3 * (J.aVec j + (J.f3 / S) * J.lam j + S / (n : ℝ)) +
            (S ^ 2 / (n : ℝ)) * J.lam j -
            μ * J.f3 * (J.aVec j + (J.f3 / S) * J.lam j + S / (n : ℝ)) := by
              rw [ha]
      _ = ((1 - μ) * J.f3 * S / (n : ℝ)) +
            (J.fDev + (1 - μ) * J.f3 ^ 2 / S + S ^ 2 / (n : ℝ)) * J.lam j +
            (J.aTilde + (1 - μ) * J.f3) * J.aVec j +
            (S * J.lam j * J.aVec j - J.fDev * J.lam j - J.aTilde * J.aVec j) := by
              field_simp [hS0, hn0]; ring
  have hsum_Sq :
      (∑ j : Fin n, S * J.qMuVec μ j) = (1 - μ) * J.f3 * S := by
    simp_rw [hSq]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, J.minimal_trace,
      J.sum_aVec_eq_zero hn, hb1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn0]; ring
  have hsum_lam_Sq :
      (∑ j : Fin n, J.lam j * (S * J.qMuVec μ j)) =
        (J.fDev + (1 - μ) * J.f3 ^ 2 / S + S ^ 2 / (n : ℝ)) * S := by
    have hexp :
        (∑ j : Fin n, J.lam j * (S * J.qMuVec μ j)) =
          ((1 - μ) * J.f3 * S / (n : ℝ)) * (∑ j : Fin n, J.lam j) +
            (J.fDev + (1 - μ) * J.f3 ^ 2 / S + S ^ 2 / (n : ℝ)) *
              (∑ j : Fin n, (J.lam j) ^ 2) +
            (J.aTilde + (1 - μ) * J.f3) * (∑ j : Fin n, J.lam j * J.aVec j) +
            (∑ j : Fin n, J.lam j * J.bTilde j) := by
      simp_rw [hSq]
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, J.minimal_trace, J.norm_sq, J.sum_lam_mul_aVec_eq_zero hS, hb2]
    ring
  unfold psiMuVec
  have h1 : S * (∑ j : Fin n, J.qMuVec μ j) = ∑ j : Fin n, S * J.qMuVec μ j := Finset.mul_sum ..
  have h2 :
      S * (∑ j : Fin n, J.lam j * J.qMuVec μ j) = ∑ j : Fin n, J.lam j * (S * J.qMuVec μ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  calc
    S * (J.qMuVec μ i - (∑ j : Fin n, J.qMuVec μ j) / (n : ℝ) -
        ((∑ j : Fin n, J.lam j * J.qMuVec μ j) / S) * J.lam i)
        = S * J.qMuVec μ i - (S * ∑ j : Fin n, J.qMuVec μ j) / (n : ℝ) -
            ((S * ∑ j : Fin n, J.lam j * J.qMuVec μ j) / S) * J.lam i := by
              field_simp [hS0, hn0]
    _ = (J.aTilde + (1 - μ) * J.f3) * J.aVec i + J.bTilde i := by
          rw [h1, hsum_Sq, h2, hsum_lam_Sq, hSq i]
          field_simp [hS0, hn0]; ring

/-- **Sharpened General-`μ` Orthogonal Projection Inequality (unrelaxed `αₙ = (n - 2) / (n - 3)`)**:
for every `CSCMinimalHypersurfaceJet n S` with `n ≥ 4`, `S > 0`, and every real multiplier `μ ∈ ℝ`,
`((1 - 2 / n) S³ - 2 S f - ((n - 1) / (n - 2)) f₃²) * (αₙ (f / S²) + (2 - αₙ) |φ_{*,μ}|²)
  ≥ 2 αₙ (μ - 1 + 1 / (n - 2))² f₃² |φ_{*,μ}|²`,
where `αₙ = (n - 2) / (n - 3)`. Holds unconditionally for all `f ≥ 0` and all `ψ_μ`. -/
theorem sharpened_general_mu_projection_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hS : 0 < S) (μ : ℝ) :
    let αn : ℝ := ((n : ℝ) - 2) / ((n : ℝ) - 3)
    2 * αn * (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * J.f3 ^ 2 * J.phiStarMuSq μ ≤
      ((1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev -
          (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2) *
        (αn * (J.fDev / S ^ 2) + (2 - αn) * J.phiStarMuSq μ) := by
  intro αn
  have hn_pos : 0 < n := by omega
  have hn_gt3 : (3 : ℝ) < (n : ℝ) := by exact_mod_cast (show 3 < n by omega)
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hα_pos : 0 < αn := div_pos (by linarith) (by linarith)
  have htwo_sub_α : 0 ≤ 2 - αn := by
    dsimp only [αn]
    have hnum : 2 - ((n : ℝ) - 2) / ((n : ℝ) - 3) = ((n : ℝ) - 4) / ((n : ℝ) - 3) := by
      have hn3 : (n : ℝ) - 3 ≠ 0 := by linarith
      field_simp [hn3]; ring
    rw [hnum]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (by linarith) (by linarith)
  rcases eq_or_lt_of_le J.fDev_nonneg with hf_zero | hf_pos
  · -- When `f = 0`, `|φ_{*,μ}|² ≤ f / S² = 0`, so `|φ_{*,μ}|² = 0` and both sides vanish.
    have hphi_le := J.phiStarMuSq_le μ
    rw [← hf_zero] at hphi_le
    have hphi_zero : J.phiStarMuSq μ = 0 :=
      le_antisymm (by simpa using hphi_le) (J.phiStarMuSq_nonneg μ)
    rw [← hf_zero, hphi_zero]
    simp
  · -- When `f > 0`, use `jacobi_residual_lower_bound` and `mul_psiMuVec_eq`.
    have hf0 : J.fDev ≠ 0 := ne_of_gt hf_pos
    obtain ⟨_, _, hb3⟩ := J.bTilde_orth hn_pos hS hf_pos
    set U : ℝ := J.aTilde + J.f3 / ((n : ℝ) - 2)
    set V : ℝ := J.aTilde + (1 - μ) * J.f3
    set W : ℝ := (1 / J.fDev) * (∑ i : Fin n, (J.bTilde i) ^ 2)
    have hW_nonneg : 0 ≤ W :=
      mul_nonneg (div_nonneg zero_le_one (le_of_lt hf_pos))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hUV : U - V = (μ - 1 + 1 / ((n : ℝ) - 2)) * J.f3 := by
      dsimp only [U, V]; ring
    have hY_lb :
        αn * U ^ 2 + 2 * W ≤
          (1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev -
            (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2 := by
      have hres := J.jacobi_residual_lower_bound hn hS hf_pos
      have hW_eq : (2 / J.fDev) * (∑ i : Fin n, (J.bTilde i) ^ 2) = 2 * W := by
        dsimp only [W]; ring
      rw [hW_eq] at hres
      exact hres
    -- Compute `S² * psiMuSq μ = f * (V² + W)` and `S² * ⟨φ, ψ_μ⟩ = f * V`
    have hS2_psiSq : S ^ 2 * J.psiMuSq μ = J.fDev * (V ^ 2 + W) := by
      have hsum :
          S ^ 2 * J.psiMuSq μ = ∑ i : Fin n, (S * J.psiMuVec μ i) ^ 2 := by
        unfold psiMuSq
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [hsum]
      simp_rw [J.mul_psiMuVec_eq hn_pos hS hf_pos μ]
      have hexp :
          (∑ i : Fin n, (V * J.aVec i + J.bTilde i) ^ 2) =
            V ^ 2 * J.fDev + 2 * V * (∑ i : Fin n, J.aVec i * J.bTilde i) +
              (∑ i : Fin n, (J.bTilde i) ^ 2) := by
        unfold fDev
        simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
        · refine Finset.sum_congr rfl fun i _ => ?_; ring
        · refine Finset.sum_congr rfl fun i _ => ?_; ring
      dsimp only [V, W] at hexp ⊢
      rw [hexp, hb3]
      field_simp [hf0]; ring
    have hS2_inner :
        S ^ 2 * (∑ i : Fin n, J.phiVec i * J.psiMuVec μ i) = J.fDev * V := by
      have hsum :
          S ^ 2 * (∑ i : Fin n, J.phiVec i * J.psiMuVec μ i) =
            ∑ i : Fin n, J.aVec i * (S * J.psiMuVec μ i) := by
        unfold phiVec
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hS0]
      rw [hsum]
      simp_rw [J.mul_psiMuVec_eq hn_pos hS hf_pos μ]
      have hexp :
          (∑ i : Fin n, J.aVec i * (V * J.aVec i + J.bTilde i)) =
            V * J.fDev + (∑ i : Fin n, J.aVec i * J.bTilde i) := by
        rw [show J.fDev = ∑ i : Fin n, (J.aVec i) ^ 2 by rfl]
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      dsimp only [V] at hexp ⊢
      rw [hexp, hb3]; ring
    by_cases hpsi : J.psiMuSq μ = 0
    · -- `ψ_μ = 0` implies `V² + W = 0`, hence `V = 0`, `W = 0`, and `|φ_{*,μ}|² = f / S²`
      have hVW0 : V ^ 2 + W = 0 := by
        have h0 : J.fDev * (V ^ 2 + W) = 0 := by
          rw [← hS2_psiSq, hpsi, mul_zero]
        rcases mul_eq_zero.mp h0 with hfz | hvw
        · exact absurd hfz hf0
        · exact hvw
      have hV0 : V = 0 := by
        have hV2 : V ^ 2 ≤ 0 := by linarith [hVW0, hW_nonneg]
        exact sq_eq_zero_iff.mp (le_antisymm hV2 (sq_nonneg _))
      have hW0 : W = 0 := by linarith [hVW0, sq_nonneg V]
      have hphi_eq : J.phiStarMuSq μ = J.fDev / S ^ 2 := by
        unfold phiStarMuSq phiStarMuVec
        simp [hpsi, J.sum_phiVec_sq_eq]
      rw [hphi_eq]
      have hfac : αn * (J.fDev / S ^ 2) + (2 - αn) * (J.fDev / S ^ 2) = 2 * (J.fDev / S ^ 2) := by
        ring
      rw [hfac]
      have hU_eq : U ^ 2 = (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * J.f3 ^ 2 := by
        have hu : U = (μ - 1 + 1 / ((n : ℝ) - 2)) * J.f3 := by linarith [hUV, hV0]
        rw [hu]; ring
      have hY_simple :
          αn * ((μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * J.f3 ^ 2) ≤
            (1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev -
              (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2 := by
        rw [hU_eq, hW0] at hY_lb
        linarith
      have hfS_pos : 0 ≤ J.fDev / S ^ 2 := div_nonneg (le_of_lt hf_pos) (sq_nonneg S)
      have hmul := mul_le_mul_of_nonneg_right hY_simple (mul_nonneg zero_le_two hfS_pos)
      linarith
    · -- `ψ_μ ≠ 0` implies `V² + W > 0` and `(V² + W) * |φ_{*,μ}|² = (f / S²) * W`
      have hpsi_pos : 0 < J.psiMuSq μ :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hpsi)
      have hVW_pos : 0 < V ^ 2 + W := by
        have hpos : 0 < J.fDev * (V ^ 2 + W) := by
          rw [← hS2_psiSq]
          exact mul_pos (sq_pos_of_pos hS) hpsi_pos
        exact pos_of_mul_pos_right hpos (le_of_lt hf_pos)
      have hVW0 : V ^ 2 + W ≠ 0 := ne_of_gt hVW_pos
      have hphi_formula : J.phiStarMuSq μ = (J.fDev / S ^ 2) * (W / (V ^ 2 + W)) := by
        unfold phiStarMuSq phiStarMuVec
        simp only [hpsi, ↓reduceIte]
        set c := (∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) / J.psiMuSq μ
        have horth :
            (∑ i : Fin n, (J.phiVec i - c * J.psiMuVec μ i) ^ 2) =
              J.fDev / S ^ 2 -
                (∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) ^ 2 / J.psiMuSq μ := by
          have hexp :
              (∑ i : Fin n, (J.phiVec i - c * J.psiMuVec μ i) ^ 2) =
                (∑ i : Fin n, (J.phiVec i) ^ 2) -
                  2 * c * (∑ i : Fin n, J.phiVec i * J.psiMuVec μ i) +
                  c ^ 2 * J.psiMuSq μ := by
            unfold psiMuSq
            simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
            refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) ?_
            · refine Finset.sum_congr rfl fun i _ => ?_; ring
            · refine Finset.sum_congr rfl fun i _ => ?_; ring
          rw [hexp, J.sum_phiVec_sq_eq]
          dsimp only [c]
          field_simp [hpsi]
          ring
        rw [horth]
        have hpsi_eq : J.psiMuSq μ = J.fDev * (V ^ 2 + W) / S ^ 2 := by
          rw [← hS2_psiSq]; field_simp [hS0]
        have hinner_eq : (∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) = J.fDev * V / S ^ 2 := by
          rw [← hS2_inner]; field_simp [hS0]
        rw [hpsi_eq, hinner_eq]
        field_simp [hS0, hf0, hVW0]
        ring
      -- Use the perfect-square identity `(αn U² + 2 W)(αn V² + 2 W) - 2 αn (U - V)² W = (αn U V + 2 W)² ≥ 0`
      have hcomb_nonneg :
          0 ≤ αn * (J.fDev / S ^ 2) + (2 - αn) * J.phiStarMuSq μ :=
        add_nonneg
          (mul_nonneg (le_of_lt hα_pos) (div_nonneg (le_of_lt hf_pos) (sq_nonneg S)))
          (mul_nonneg htwo_sub_α (J.phiStarMuSq_nonneg μ))
      have hstep1 :
          (αn * U ^ 2 + 2 * W) * (αn * (J.fDev / S ^ 2) + (2 - αn) * J.phiStarMuSq μ) ≤
            ((1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev -
                (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2) *
              (αn * (J.fDev / S ^ 2) + (2 - αn) * J.phiStarMuSq μ) :=
        mul_le_mul_of_nonneg_right hY_lb hcomb_nonneg
      have hUV_sq : (U - V) ^ 2 = (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * J.f3 ^ 2 := by
        rw [hUV]; ring
      have hsq_id :
          (αn * U ^ 2 + 2 * W) * (αn * (J.fDev / S ^ 2) +
              (2 - αn) * ((J.fDev / S ^ 2) * (W / (V ^ 2 + W)))) -
            2 * αn * (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * J.f3 ^ 2 *
              ((J.fDev / S ^ 2) * (W / (V ^ 2 + W))) =
            (J.fDev / S ^ 2) * ((αn * U * V + 2 * W) ^ 2 / (V ^ 2 + W)) := by
        calc
          (αn * U ^ 2 + 2 * W) * (αn * (J.fDev / S ^ 2) +
              (2 - αn) * ((J.fDev / S ^ 2) * (W / (V ^ 2 + W)))) -
            2 * αn * (μ - 1 + 1 / ((n : ℝ) - 2)) ^ 2 * J.f3 ^ 2 *
              ((J.fDev / S ^ 2) * (W / (V ^ 2 + W)))
              = (αn * U ^ 2 + 2 * W) * (αn * (J.fDev / S ^ 2) +
                  (2 - αn) * ((J.fDev / S ^ 2) * (W / (V ^ 2 + W)))) -
                2 * αn * (U - V) ^ 2 * ((J.fDev / S ^ 2) * (W / (V ^ 2 + W))) := by
                  rw [hUV]; ring
          _ = (J.fDev / S ^ 2) * ((αn * U * V + 2 * W) ^ 2 / (V ^ 2 + W)) := by
                field_simp [hS0, hVW0]; ring
      have hrhs_nonneg :
          0 ≤ (J.fDev / S ^ 2) * ((αn * U * V + 2 * W) ^ 2 / (V ^ 2 + W)) :=
        mul_nonneg (div_nonneg (le_of_lt hf_pos) (sq_nonneg S))
          (div_nonneg (sq_nonneg _) (le_of_lt hVW_pos))
      rw [hphi_formula] at hstep1 ⊢
      linarith [hstep1, hsq_id, hrhs_nonneg]

/-! ### Singularity-Free Coupled `(uJac, aEff, wJac)` Decomposition for Symmetrized 4-Tensors -/

/-- Singularity-free shifted cubic-deviation scalar `uJac` (`0` when `fDev = 0`, and
`aTilde + f₃ / (n - 2)` when `fDev > 0`). -/
noncomputable def uJac {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  if J.fDev = 0 then 0 else J.aTilde + J.f3 / ((n : ℝ) - 2)

/-- Effective cubic-deviation scalar `aEff = uJac - f₃ / (n - 2)` (equals `aTilde` whenever
`fDev > 0`). -/
noncomputable def aEff {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  J.uJac - J.f3 / ((n : ℝ) - 2)

/-- Singularity-free Jacobi residual weight `wJac` (`0` when `fDev = 0`, and
`(1 / fDev) ∑_i bTilde_i²` when `fDev > 0`). -/
noncomputable def wJac {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  if J.fDev = 0 then 0 else (1 / J.fDev) * (∑ i : Fin n, (J.bTilde i) ^ 2)

theorem wJac_nonneg {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) :
    0 ≤ J.wJac := by
  unfold wJac
  split_ifs with hf0
  · exact le_rfl
  · have hf_pos : 0 < J.fDev := lt_of_le_of_ne J.fDev_nonneg (Ne.symm hf0)
    exact mul_nonneg (div_nonneg zero_le_one (le_of_lt hf_pos))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem aVec_eq_zero_of_fDev_eq_zero {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hf0 : J.fDev = 0) (i : Fin n) : J.aVec i = 0 := by
  have hle : (J.aVec i) ^ 2 ≤ J.fDev := by
    unfold fDev
    exact Finset.single_le_sum (f := fun j : Fin n => (J.aVec j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hf0] at hle
  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

/-- Unconditional Jacobi residual inequality valid for all `fDev ≥ 0` (`n ≥ 4`, `0 < S`):
`((n - 2) / (n - 3)) uJac² + 2 wJac ≤ (1 - 2 / n) S³ - 2 S fDev - ((n - 1) / (n - 2)) f₃²`. -/
theorem jacobi_uJac_wJac_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hS : 0 < S) :
    (((n : ℝ) - 2) / ((n : ℝ) - 3)) * J.uJac ^ 2 + 2 * J.wJac ≤
      (1 - 2 / (n : ℝ)) * S ^ 3 - 2 * S * J.fDev -
        (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2 := by
  rcases eq_or_lt_of_le J.fDev_nonneg with hf0 | hf_pos
  · unfold uJac wJac
    rw [← hf0]
    simp only [↓reduceIte]
    have htr := J.jacobi_four_block_trace_bound hn hS
    rw [← hf0] at htr
    linarith
  · have hf_ne : J.fDev ≠ 0 := ne_of_gt hf_pos
    unfold uJac wJac
    simp only [hf_ne, ↓reduceIte]
    have hres := J.jacobi_residual_lower_bound hn hS hf_pos
    have h2eq : 2 * (1 / J.fDev * ∑ i : Fin n, (J.bTilde i) ^ 2) =
        (2 / J.fDev) * (∑ i : Fin n, (J.bTilde i) ^ 2) := by ring
    linarith [hres, h2eq]

/-- Exact sixth-order deviation contraction identity (valid unconditionally for all `fDev ≥ 0`):
`∑_i λ_i² a_i² = (fDev / S²) * (S * fDev + aEff² + wJac)`. -/
theorem sum_lam_sq_aVec_sq_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) :
    (∑ i : Fin n, (J.lam i) ^ 2 * (J.aVec i) ^ 2) =
      (J.fDev / S ^ 2) * (S * J.fDev + J.aEff ^ 2 + J.wJac) := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  rcases eq_or_lt_of_le J.fDev_nonneg with hf0 | hf_pos
  · have ha0 : ∀ i : Fin n, J.aVec i = 0 := J.aVec_eq_zero_of_fDev_eq_zero hf0.symm
    rw [← hf0]
    simp [ha0]
  · have hf_ne : J.fDev ≠ 0 := ne_of_gt hf_pos
    obtain ⟨_, hb2, hb3⟩ := J.bTilde_orth hn hS hf_pos
    have haEff : J.aEff = J.aTilde := by
      unfold aEff uJac
      simp only [hf_ne, ↓reduceIte]
      ring
    have hwEq : J.fDev * J.wJac = ∑ i : Fin n, (J.bTilde i) ^ 2 := by
      unfold wJac
      simp only [hf_ne, ↓reduceIte]
      field_simp [hf_ne]
    have hpt : ∀ i : Fin n,
        S ^ 2 * ((J.lam i) ^ 2 * (J.aVec i) ^ 2) =
          (J.fDev * J.lam i + J.aTilde * J.aVec i + J.bTilde i) ^ 2 := by
      intro i
      unfold bTilde
      ring
    have hsum_sq :
        S ^ 2 * (∑ i : Fin n, (J.lam i) ^ 2 * (J.aVec i) ^ 2) =
          J.fDev ^ 2 * S + J.aTilde ^ 2 * J.fDev + (∑ i : Fin n, (J.bTilde i) ^ 2) := by
      rw [Finset.mul_sum]
      simp_rw [hpt]
      have hexp :
          (∑ i : Fin n, (J.fDev * J.lam i + J.aTilde * J.aVec i + J.bTilde i) ^ 2) =
            J.fDev ^ 2 * (∑ i : Fin n, (J.lam i) ^ 2) +
              J.aTilde ^ 2 * J.fDev +
              (∑ i : Fin n, (J.bTilde i) ^ 2) +
              2 * J.fDev * J.aTilde * (∑ i : Fin n, J.lam i * J.aVec i) +
              2 * J.fDev * (∑ i : Fin n, J.lam i * J.bTilde i) +
              2 * J.aTilde * (∑ i : Fin n, J.aVec i * J.bTilde i) := by
        rw [show J.aTilde ^ 2 * J.fDev = J.aTilde ^ 2 * (∑ i : Fin n, (J.aVec i) ^ 2) by rfl]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, J.norm_sq, J.sum_lam_mul_aVec_eq_zero hS, hb2, hb3]
      ring
    rw [← hwEq] at hsum_sq
    rw [haEff]
    field_simp [hS0]
    linarith

/-- Exact fifth-order deviation contraction identity (valid unconditionally for all `fDev ≥ 0`):
`∑_i λ_i³ a_i = (fDev / S) * (aEff + f₃)`. -/
theorem sum_lam_cube_aVec_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) :
    (∑ i : Fin n, (J.lam i) ^ 3 * J.aVec i) =
      (J.fDev / S) * (J.aEff + J.f3) := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  rcases eq_or_lt_of_le J.fDev_nonneg with hf0 | hf_pos
  · have ha0 : ∀ i : Fin n, J.aVec i = 0 := J.aVec_eq_zero_of_fDev_eq_zero hf0.symm
    rw [← hf0]
    simp [ha0]
  · have hf_ne : J.fDev ≠ 0 := ne_of_gt hf_pos
    have haEff : J.aEff = J.aTilde := by
      unfold aEff uJac
      simp only [hf_ne, ↓reduceIte]
      ring
    have hlam2a : (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) = J.fDev := by
      have hs :
          (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) =
            J.fDev + (J.f3 / S) * (∑ i : Fin n, J.lam i * J.aVec i) +
              (S / (n : ℝ)) * (∑ i : Fin n, J.aVec i) := by
        unfold fDev aVec
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hs, J.sum_lam_mul_aVec_eq_zero hS, J.sum_aVec_eq_zero hn]
      ring
    have hexp :
        (∑ i : Fin n, (J.lam i) ^ 3 * J.aVec i) =
          (∑ i : Fin n, J.lam i * (J.aVec i) ^ 2) +
            (J.f3 / S) * (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) +
            (S / (n : ℝ)) * (∑ i : Fin n, J.lam i * J.aVec i) := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have ha : (J.lam i) ^ 2 = J.aVec i + (J.f3 / S) * J.lam i + S / (n : ℝ) := by
        unfold aVec; ring
      calc
        (J.lam i) ^ 3 * J.aVec i = J.lam i * J.aVec i * (J.lam i) ^ 2 := by ring
        _ = J.lam i * J.aVec i * (J.aVec i + (J.f3 / S) * J.lam i + S / (n : ℝ)) := by rw [ha]
        _ = J.lam i * (J.aVec i) ^ 2 + (J.f3 / S) * ((J.lam i) ^ 2 * J.aVec i) +
              (S / (n : ℝ)) * (J.lam i * J.aVec i) := by ring
    rw [hexp, hlam2a, J.sum_lam_mul_aVec_eq_zero hS, haEff]
    unfold aTilde
    field_simp [hS0, hf_ne]
    ring

/-- Singularity-free coupled orthogonal-projection bound for any upper bound `Wub ≥ J.wJac`:
`((aEff + (1 - μ) f₃)² + Wub) * |φ_{*,μ}|² ≤ (fDev / S²) * Wub`. -/
theorem coupled_phiStarMuSq_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (μ Wub : ℝ) (hW : J.wJac ≤ Wub) :
    ((J.aEff + (1 - μ) * J.f3) ^ 2 + Wub) * J.phiStarMuSq μ ≤
      (J.fDev / S ^ 2) * Wub := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hW_nn : 0 ≤ Wub := le_trans J.wJac_nonneg hW
  rcases eq_or_lt_of_le J.fDev_nonneg with hf0 | hf_pos
  · have hphi_le := J.phiStarMuSq_le μ
    rw [← hf0] at hphi_le
    have hphi0 : J.phiStarMuSq μ = 0 :=
      le_antisymm (by simpa using hphi_le) (J.phiStarMuSq_nonneg μ)
    rw [← hf0, hphi0]
    simp
  · have hf_ne : J.fDev ≠ 0 := ne_of_gt hf_pos
    obtain ⟨_, _, hb3⟩ := J.bTilde_orth hn hS hf_pos
    have haEff : J.aEff = J.aTilde := by
      unfold aEff uJac
      simp only [hf_ne, ↓reduceIte]
      ring
    have hwEq : J.wJac = (1 / J.fDev) * (∑ i : Fin n, (J.bTilde i) ^ 2) := by
      unfold wJac
      simp only [hf_ne, ↓reduceIte]
    set V : ℝ := J.aTilde + (1 - μ) * J.f3
    set W : ℝ := J.wJac
    have hS2_psiSq : S ^ 2 * J.psiMuSq μ = J.fDev * (V ^ 2 + W) := by
      have hsum : S ^ 2 * J.psiMuSq μ = ∑ i : Fin n, (S * J.psiMuVec μ i) ^ 2 := by
        unfold psiMuSq
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      simp_rw [J.mul_psiMuVec_eq hn hS hf_pos μ]
      have hexp :
          (∑ i : Fin n, (V * J.aVec i + J.bTilde i) ^ 2) =
            V ^ 2 * J.fDev + 2 * V * (∑ i : Fin n, J.aVec i * J.bTilde i) +
              (∑ i : Fin n, (J.bTilde i) ^ 2) := by
        unfold fDev
        simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
        · refine Finset.sum_congr rfl fun i _ => by ring
        · refine Finset.sum_congr rfl fun i _ => by ring
      dsimp only [V, W] at hexp hwEq ⊢
      rw [hexp, hb3, hwEq]
      field_simp [hf_ne]; ring
    have hS2_inner :
        S ^ 2 * (∑ i : Fin n, J.phiVec i * J.psiMuVec μ i) = J.fDev * V := by
      have hsum :
          S ^ 2 * (∑ i : Fin n, J.phiVec i * J.psiMuVec μ i) =
            ∑ i : Fin n, J.aVec i * (S * J.psiMuVec μ i) := by
        unfold phiVec
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hS0]
      rw [hsum]
      simp_rw [J.mul_psiMuVec_eq hn hS hf_pos μ]
      have hexp :
          (∑ i : Fin n, J.aVec i * (V * J.aVec i + J.bTilde i)) =
            V * J.fDev + (∑ i : Fin n, J.aVec i * J.bTilde i) := by
        rw [show J.fDev = ∑ i : Fin n, (J.aVec i) ^ 2 by rfl]
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      dsimp only [V] at hexp ⊢
      rw [hexp, hb3]; ring
    rw [haEff]
    change (V ^ 2 + Wub) * J.phiStarMuSq μ ≤ (J.fDev / S ^ 2) * Wub
    by_cases hpsi : J.psiMuSq μ = 0
    · have hVW0 : V ^ 2 + W = 0 := by
        have h0 : J.fDev * (V ^ 2 + W) = 0 := by rw [← hS2_psiSq, hpsi, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_left hf_ne
      have hV0 : V = 0 := by
        have hV2 : V ^ 2 ≤ 0 := by linarith [hVW0, J.wJac_nonneg]
        exact sq_eq_zero_iff.mp (le_antisymm hV2 (sq_nonneg _))
      have hphi_eq : J.phiStarMuSq μ = J.fDev / S ^ 2 := by
        unfold phiStarMuSq phiStarMuVec
        simp [hpsi, J.sum_phiVec_sq_eq]
      rw [hV0, hphi_eq]
      linarith
    · have hpsi_pos : 0 < J.psiMuSq μ :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hpsi)
      have hVW_pos : 0 < V ^ 2 + W := by
        have hpos : 0 < J.fDev * (V ^ 2 + W) := by
          rw [← hS2_psiSq]; exact mul_pos (sq_pos_of_pos hS) hpsi_pos
        exact pos_of_mul_pos_right hpos (le_of_lt hf_pos)
      have hVW0 : V ^ 2 + W ≠ 0 := ne_of_gt hVW_pos
      have hphi_formula : J.phiStarMuSq μ = (J.fDev / S ^ 2) * (W / (V ^ 2 + W)) := by
        unfold phiStarMuSq phiStarMuVec
        simp only [hpsi, ↓reduceIte]
        set c := (∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) / J.psiMuSq μ
        have horth :
            (∑ i : Fin n, (J.phiVec i - c * J.psiMuVec μ i) ^ 2) =
              J.fDev / S ^ 2 -
                (∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) ^ 2 / J.psiMuSq μ := by
          have hexp :
              (∑ i : Fin n, (J.phiVec i - c * J.psiMuVec μ i) ^ 2) =
                (∑ i : Fin n, (J.phiVec i) ^ 2) -
                  2 * c * (∑ i : Fin n, J.phiVec i * J.psiMuVec μ i) +
                  c ^ 2 * J.psiMuSq μ := by
            unfold psiMuSq
            simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
            refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) ?_
            · refine Finset.sum_congr rfl fun i _ => by ring
            · refine Finset.sum_congr rfl fun i _ => by ring
          rw [hexp, J.sum_phiVec_sq_eq]
          dsimp only [c]
          field_simp [hpsi]; ring
        rw [horth]
        have hpsi_eq : J.psiMuSq μ = J.fDev * (V ^ 2 + W) / S ^ 2 := by
          rw [← hS2_psiSq]; field_simp [hS0]
        have hinner_eq : (∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) = J.fDev * V / S ^ 2 := by
          rw [← hS2_inner]; field_simp [hS0]
        rw [hpsi_eq, hinner_eq]
        field_simp [hS0, hf_ne, hVW0]; ring
      rw [hphi_formula]
      have hdiff :
          (J.fDev / S ^ 2) * Wub - (V ^ 2 + Wub) * ((J.fDev / S ^ 2) * (W / (V ^ 2 + W))) =
            (J.fDev / S ^ 2) * (V ^ 2 * (Wub - W) / (V ^ 2 + W)) := by
        field_simp [hS0, hVW0]; ring
      have hnn : 0 ≤ (J.fDev / S ^ 2) * (V ^ 2 * (Wub - W) / (V ^ 2 + W)) :=
        mul_nonneg (div_nonneg (le_of_lt hf_pos) (sq_nonneg S))
          (div_nonneg (mul_nonneg (sq_nonneg V) (by linarith [hW])) (le_of_lt hVW_pos))
      have _ := hW_nn
      linarith

/-- **Exact Cubic-Deviation Contraction Identity**:
whenever `0 < J.fDev`, `S * J.fDev + J.aEff ^ 2 + J.wJac` admits the exact third-moment
representation `S ^ 3 / n + J.f3 * J.aEff + (S ^ 2 / J.fDev) * ∑_i (J.aVec i) ^ 3`. -/
theorem sum_lam_sq_aVec_sq_cubic_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (hf : 0 < J.fDev) :
    S * J.fDev + J.aEff ^ 2 + J.wJac =
      S ^ 3 / (n : ℝ) + J.f3 * J.aEff +
        (S ^ 2 / J.fDev) * (∑ i : Fin n, (J.aVec i) ^ 3) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hf0 : J.fDev ≠ 0 := ne_of_gt hf
  have haEff : J.aEff = J.aTilde := by
    unfold aEff uJac
    simp only [hf0, ↓reduceIte]
    ring
  have hlhs := J.sum_lam_sq_aVec_sq_eq hn hS
  have hrhs :
      (∑ i : Fin n, (J.lam i) ^ 2 * (J.aVec i) ^ 2) =
        (∑ i : Fin n, (J.aVec i) ^ 3) +
          (J.f3 / S) * (∑ i : Fin n, J.lam i * (J.aVec i) ^ 2) +
          (S / (n : ℝ)) * J.fDev := by
    rw [show J.fDev = ∑ i : Fin n, (J.aVec i) ^ 2 by rfl]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha : (J.lam i) ^ 2 = J.aVec i + (J.f3 / S) * J.lam i + S / (n : ℝ) := by
      unfold aVec; ring
    rw [ha]; ring
  have hlam_a2 : (∑ i : Fin n, J.lam i * (J.aVec i) ^ 2) = (J.fDev / S) * J.aEff := by
    rw [haEff]; unfold aTilde; field_simp [hS0, hf0]
  rw [hlam_a2] at hrhs
  have hcomb :
      (J.fDev / S ^ 2) * (S * J.fDev + J.aEff ^ 2 + J.wJac) =
        (∑ i : Fin n, (J.aVec i) ^ 3) +
          (J.f3 / S) * ((J.fDev / S) * J.aEff) +
          (S / (n : ℝ)) * J.fDev := by
    linarith [hlhs, hrhs]
  have hmul := congrArg ((S ^ 2 / J.fDev) * ·) hcomb
  have hl :
      (S ^ 2 / J.fDev) * ((J.fDev / S ^ 2) * (S * J.fDev + J.aEff ^ 2 + J.wJac)) =
        S * J.fDev + J.aEff ^ 2 + J.wJac := by
    field_simp [hS0, hf0]
  have hr :
      (S ^ 2 / J.fDev) *
          ((∑ i : Fin n, (J.aVec i) ^ 3) +
            (J.f3 / S) * ((J.fDev / S) * J.aEff) +
            (S / (n : ℝ)) * J.fDev) =
        S ^ 3 / (n : ℝ) + J.f3 * J.aEff +
          (S ^ 2 / J.fDev) * (∑ i : Fin n, (J.aVec i) ^ 3) := by
    field_simp [hn0, hS0, hf0]; ring
  linarith [hmul, hl, hr]

/-- **Unconditional Master Cubic-Deviation Bound (`n ≥ 4`, `S > 0`, all `fDev ≥ 0`)**:
`S * J.fDev + J.aEff ^ 2 + J.wJac ≤ S ^ 3 / n + J.f3 * J.aEff + ((n - 2) / √(n (n - 1))) S ^ 2 √(J.fDev)`.
Combines `sum_lam_sq_aVec_sq_cubic_eq` with the sharp zero-sum skewness inequality
`sq_sum_cube_le_of_sum_zero` when `J.fDev > 0`, and follows from `jacobi_four_block_trace_bound`
when `J.fDev = 0`. -/
theorem cubic_deviation_master_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hS : 0 < S) :
    S * J.fDev + J.aEff ^ 2 + J.wJac ≤
      S ^ 3 / (n : ℝ) + J.f3 * J.aEff +
        (((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) * S ^ 2 * Real.sqrt J.fDev := by
  have hn_pos : 0 < n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := ne_of_gt hn2_pos
  rcases eq_or_lt_of_le J.fDev_nonneg with hf0 | hf_pos
  · have hfz : J.fDev = 0 := hf0.symm
    have hu0 : J.uJac = 0 := by unfold uJac; simp [hfz]
    have hw0 : J.wJac = 0 := by unfold wJac; simp [hfz]
    have ha0 : J.aEff = -J.f3 / ((n : ℝ) - 2) := by unfold aEff; rw [hu0]; ring
    have htr := J.jacobi_four_block_trace_bound hn hS
    rw [hfz] at htr
    rw [hfz, hw0, ha0, Real.sqrt_zero, mul_zero]
    have hid :
        (S ^ 3 / (n : ℝ) + J.f3 * (-J.f3 / ((n : ℝ) - 2))) - (-J.f3 / ((n : ℝ) - 2)) ^ 2 =
          (1 / ((n : ℝ) - 2)) *
            ((1 - 2 / (n : ℝ)) * S ^ 3 - (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2) := by
      field_simp [hn0, hn2]; ring
    have hnn :
        0 ≤ (1 / ((n : ℝ) - 2)) *
            ((1 - 2 / (n : ℝ)) * S ^ 3 - (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2) :=
      mul_nonneg (div_nonneg zero_le_one (le_of_lt hn2_pos)) (by linarith [htr])
    linarith [hid, hnn]
  · have hf_ne : J.fDev ≠ 0 := ne_of_gt hf_pos
    rw [J.sum_lam_sq_aVec_sq_cubic_eq hn_pos hS hf_pos]
    have hskew := sq_sum_cube_le_of_sum_zero hn3 J.aVec (J.sum_aVec_eq_zero hn_pos)
    change (∑ i : Fin n, (J.aVec i) ^ 3) ^ 2 ≤
      (((n : ℝ) - 2) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) * J.fDev ^ 3 at hskew
    have hnn1_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) hn1_pos
    set c : ℝ := ((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))
    have hc_nn : 0 ≤ c :=
      div_nonneg (le_of_lt hn2_pos) (Real.sqrt_nonneg _)
    set B : ℝ := c * (J.fDev * Real.sqrt J.fDev)
    have hB_nn : 0 ≤ B :=
      mul_nonneg hc_nn (mul_nonneg (le_of_lt hf_pos) (Real.sqrt_nonneg _))
    have hB_sq : B ^ 2 = (((n : ℝ) - 2) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) * J.fDev ^ 3 := by
      dsimp only [B, c]
      have hrt1 : (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) :=
        Real.sq_sqrt (le_of_lt hnn1_pos)
      have hrt2 : (Real.sqrt J.fDev) ^ 2 = J.fDev := Real.sq_sqrt (le_of_lt hf_pos)
      have hrt1_ne : Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hnn1_pos)
      calc
        (((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) *
            (J.fDev * Real.sqrt J.fDev)) ^ 2
            = (((n : ℝ) - 2) ^ 2 / (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) ^ 2) *
                (J.fDev ^ 2 * (Real.sqrt J.fDev) ^ 2) := by
                field_simp [hrt1_ne]
        _ = (((n : ℝ) - 2) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) * J.fDev ^ 3 := by
              rw [hrt1, hrt2]; ring
    have hcube_le : (∑ i : Fin n, (J.aVec i) ^ 3) ≤ B := by
      rw [← hB_sq] at hskew
      by_contra hgt
      push Not at hgt
      have hp := mul_lt_mul' (le_of_lt hgt) hgt hB_nn (lt_of_le_of_lt hB_nn hgt)
      linarith [show (∑ i : Fin n, (J.aVec i) ^ 3) * (∑ i : Fin n, (J.aVec i) ^ 3) =
          (∑ i : Fin n, (J.aVec i) ^ 3) ^ 2 by ring,
        show B * B = B ^ 2 by ring, hskew, hp]
    have hmul := mul_le_mul_of_nonneg_left hcube_le
      (div_nonneg (sq_nonneg S) (le_of_lt hf_pos))
    have hr : (S ^ 2 / J.fDev) * B = c * S ^ 2 * Real.sqrt J.fDev := by
      dsimp only [B]; field_simp [hf_ne]
    linarith [hmul, hr]

/-- Normalized cubic-deviation upper bound on `x + (aEff² + wJac) / S³` (controlling `‖Sym(X)‖²`):
`J.fDev / S² + (J.aEff² + J.wJac) / S³ ≤ 1 / n + (J.f3 * J.aEff) / S³ + ((n - 2) / √(n (n - 1))) √(J.fDev / S²)`. -/
theorem sx_cubic_deviation_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hS : 0 < S) :
    J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3 ≤
      1 / (n : ℝ) + (J.f3 * J.aEff) / S ^ 3 +
        (((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) *
          Real.sqrt (J.fDev / S ^ 2) := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  have hm := div_le_div_of_nonneg_right (J.cubic_deviation_master_bound hn hS) (le_of_lt hS3)
  have hrt : Real.sqrt (J.fDev / S ^ 2) = Real.sqrt J.fDev / S := by
    rw [Real.sqrt_div J.fDev_nonneg (S ^ 2), Real.sqrt_sq (le_of_lt hS)]
  rw [hrt]
  have hl :
      (S * J.fDev + J.aEff ^ 2 + J.wJac) / S ^ 3 =
        J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3 := by
    field_simp [hS0]; ring
  have hr :
      (S ^ 3 / (n : ℝ) + J.f3 * J.aEff +
          (((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) * S ^ 2 * Real.sqrt J.fDev) /
        S ^ 3 =
      1 / (n : ℝ) + (J.f3 * J.aEff) / S ^ 3 +
        (((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) * (Real.sqrt J.fDev / S) := by
    field_simp [hS0]
  linarith [hm, hl, hr]

/-- Normalized cubic-deviation upper bound on `wJac / S³` (sharpening `coupled_phiStarMuSq_bound`
near `(x, s) = (0, 0)`):
`J.wJac / S³ + (J.aEff - (1 / 2) * J.f3)² / S³ ≤ 1 / n - J.fDev / S² + (1 / 4) * (J.f3² / S³) + ((n - 2) / √(n (n - 1))) √(J.fDev / S²)`. -/
theorem wJac_div_cube_cubic_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hS : 0 < S) :
    J.wJac / S ^ 3 + (J.aEff - (1 / 2) * J.f3) ^ 2 / S ^ 3 ≤
      1 / (n : ℝ) - J.fDev / S ^ 2 + (1 / 4) * (J.f3 ^ 2 / S ^ 3) +
        (((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) *
          Real.sqrt (J.fDev / S ^ 2) := by
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hsx := J.sx_cubic_deviation_bound hn hS
  have hid :
      (J.wJac / S ^ 3 + (J.aEff - (1 / 2) * J.f3) ^ 2 / S ^ 3) -
        (1 / (n : ℝ) - J.fDev / S ^ 2 + (1 / 4) * (J.f3 ^ 2 / S ^ 3)) =
      (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3) -
        (1 / (n : ℝ) + (J.f3 * J.aEff) / S ^ 3) := by
    field_simp [hS0]; ring
  linarith [hsx, hid]

end CSCMinimalHypersurfaceJet

end TruthMines.ChernMinimalHypersurfaceSecondGap
