module

public import Mathlib.Analysis.Matrix.Spectrum
public import TruthMines.Results.ChernMinimalHypersurfaceSecondGap.PrincipalFrameAlgebraAndQuarticProjection

/-!
# Covariant-Derivative Spectral Projections and Symmetrized Fourth-Order Hessian Bounds

Proves from first principles on any principal-frame 4-jet `CSCMinimalHypersurfaceJet n S`
(modeling the pointwise Gauss–Codazzi–Ricci–Simons–Peng–Terng curvature jet of a minimal
hypersurface in `𝕊ⁿ⁺¹(1)` with constant `S = |h|²`, while the Riemannian immersion / PDE
Omori–Yau derivation of the 4-jet and maximum-principle interfaces remains outside current Mathlib
scope):

1. **Yang–Cheng Cubic-Trace Cauchy–Schwarz Inequality (`cubic_trace_cauchy_schwarz_bound`)**:
   `3 C² ≤ (A + 2 B - 4 ∑_l D_l² / (S + (2 n / (n + 2)) λ_l²)) S (S - n)`.
2. **Frobenius Gram-Matrix Spectral Projection Inequalities (`gram_weighted_projection_bound`,
   `weighted_vecD_bound`, `gram_lam_vecD_bound`)**: proves `(2.16)`, `(2.17)`, and `(3.18)` via
   unitary diagonalization (`Matrix.IsHermitian.eigenvectorUnitary`) of the positive semidefinite
   Gram matrix `G_{kl} = ∑_{i,j} h_{ijk} h_{ijl}` for arbitrary effective gradient multiplier
   `μ ∈ ℝ` satisfying `∑_i q_{μ, i} h_{iik} = 0`.
3. **Totally Symmetrized Fourth-Order Cauchy–Schwarz and Master Quartic-Potential Bochner–Simons
   Inequality (`symmetrized_fourth_order_cauchy_schwarz`,
   `master_symmetrized_quartic_bochner_simons_bound`)**: projects onto `Sym(Z)` and `Sym(X)` in
   the totally symmetric 4-tensor subspace (reducing `||Z||² = S²` to `||Sym(Z)||² = (S² + 2 f₄)/3`
   and `||X||² = 2 S fDev` to `(2 S fDev + 8 (fDev / S²)(S fDev + aEff² + wJac)) / 3`) and proves
   full `t`-monotonicity on `(0, tStar]` for `u ∈ [0, 3 / 2]`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

open scoped BigOperators Matrix

namespace CSCMinimalHypersurfaceJet

/-! ## Third-Order Covariant-Derivative Contractions -/

/-- Weighted third-order norm `A = ∑_{i,j,k} λ_i² h_{ijk}²`. -/
def termA {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.lam i) ^ 2 * (J.h3 i j k) ^ 2

/-- Mixed third-order trace `B = ∑_{i,j,k} λ_i λ_j h_{ijk}²`. -/
def termB {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam i * J.lam j * (J.h3 i j k) ^ 2

/-- Cubic-Laplacian third-order trace `C = ∑_{i,j,k} λ_i h_{ijk}²`. -/
def termC {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam i * (J.h3 i j k) ^ 2

/-- Gradient vector `D_l = ∑_i λ_i² h_{iil} = (1 / 3) ∇_l f₃`. -/
def vecD {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (l : Fin n) : ℝ :=
  ∑ i : Fin n, (J.lam i) ^ 2 * J.h3 i i l

/-- Squared norm `∑_l D_l²`. -/
def sumDSq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  ∑ l : Fin n, (J.vecD l) ^ 2

/-- Curvature-weighted gradient norm `D = ∑_l λ_l² D_l²`. -/
def termD {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) : ℝ :=
  ∑ l : Fin n, (J.lam l) ^ 2 * (J.vecD l) ^ 2

/-- Covariant-derivative Gram matrix `G_{kl} = ∑_{i,j} h_{ijk} h_{ijl}`. -/
def gramG {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (k l : Fin n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, J.h3 i j k * J.h3 i j l

/-- Contracted symmetric matrix `B(w)_{ij} = ∑_k h_{ijk} w_k`. -/
def matB {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, J.h3 i j k * w k

theorem h3_perm_ikj {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k : Fin n) :
    J.h3 i j k = J.h3 i k j :=
  J.codazzi_symm_right i j k

theorem h3_perm_jik {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k : Fin n) :
    J.h3 i j k = J.h3 j i k :=
  J.codazzi_symm_left i j k

theorem h3_perm_kji {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k : Fin n) :
    J.h3 i j k = J.h3 k j i := by
  rw [J.codazzi_symm_right i j k, J.codazzi_symm_left i k j, J.codazzi_symm_right k i j]

theorem h3_perm_jki {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k : Fin n) :
    J.h3 i j k = J.h3 j k i := by
  rw [J.codazzi_symm_left i j k, J.codazzi_symm_right j i k]

theorem h3_perm_kij {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k : Fin n) :
    J.h3 i j k = J.h3 k i j := by
  rw [J.codazzi_symm_right i j k, J.codazzi_symm_left i k j]

/-! ## Yang–Cheng Cubic-Trace Cauchy–Schwarz Inequality (Lemma 2.2) -/

/-- **Yang–Cheng Cubic-Trace Cauchy–Schwarz Inequality (`(2.15)`)**:
`3 C² ≤ (A + 2 B - 4 ∑_l D_l² / (S + (2 n / (n + 2)) λ_l²)) S (S - n)`. -/
theorem cubic_trace_cauchy_schwarz_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) :
    3 * J.termC ^ 2 ≤
      (J.termA + 2 * J.termB -
          4 * ∑ l : Fin n,
            (J.vecD l) ^ 2 / (S + (2 * (n : ℝ) / ((n : ℝ) + 2)) * (J.lam l) ^ 2)) *
        (S * (S - (n : ℝ))) := by
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := ne_of_gt hn2_pos
  let denom : Fin n → ℝ := fun k => S + (2 * (n : ℝ) / ((n : ℝ) + 2)) * (J.lam k) ^ 2
  have hdenom_pos : ∀ k : Fin n, 0 < denom k := fun k =>
    add_pos_of_pos_of_nonneg hS
      (mul_nonneg (div_nonneg (by linarith) (le_of_lt hn2_pos)) (sq_nonneg _))
  have hdenom_ne : ∀ k : Fin n, denom k ≠ 0 := fun k => ne_of_gt (hdenom_pos k)
  let a : Fin n → ℝ := fun k => 2 * J.lam k / ((n : ℝ) + 2)
  let y : Fin n → ℝ := fun k => 2 * J.vecD k / denom k
  let M : Fin n → Fin n → Fin n → ℝ := fun i j k =>
    (J.lam i + J.lam j + J.lam k) * J.h3 i j k -
      (J.lam i * kroneckerReal i j * y k +
        J.lam j * kroneckerReal j k * y i +
        J.lam i * kroneckerReal i k * y j) +
      (kroneckerReal i j * (a k * y k) +
        kroneckerReal i k * (a j * y j) +
        kroneckerReal j k * (a i * y i))
  -- Symmetry aids on triple sums
  have hsum_lam_j :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam j * (J.h3 i j k) ^ 2) = J.termC := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [J.h3_perm_jik i j k]
  have hsum_lam_k :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam k * (J.h3 i j k) ^ 2) = J.termC := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam k * (J.h3 i j k) ^ 2)
          = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, J.lam k * (J.h3 i j k) ^ 2 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, J.lam k * (J.h3 i j k) ^ 2 := Finset.sum_comm
      _ = J.termC := by
            unfold termC
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => ?_
            rw [J.h3_perm_kij i j k]
  have hsum_lam2_j :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.lam j) ^ 2 * (J.h3 i j k) ^ 2) = J.termA := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [J.h3_perm_jik i j k]
  have hsum_lam2_k :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.lam k) ^ 2 * (J.h3 i j k) ^ 2) = J.termA := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.lam k) ^ 2 * (J.h3 i j k) ^ 2)
          = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, (J.lam k) ^ 2 * (J.h3 i j k) ^ 2 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (J.lam k) ^ 2 * (J.h3 i j k) ^ 2 := Finset.sum_comm
      _ = J.termA := by
            unfold termA
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => ?_
            rw [J.h3_perm_kij i j k]
  have hsum_lam_ik :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam i * J.lam k * (J.h3 i j k) ^ 2) = J.termB := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [J.h3_perm_ikj i j k]
  have hsum_lam_jk :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam j * J.lam k * (J.h3 i j k) ^ 2) = J.termB := by
    rw [Finset.sum_comm]
    unfold termB
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [J.h3_perm_jki i j k]
  -- 1. Inner product `∑_{i,j,k} M_{ijk} h_{ijk} = 3 C`
  have hMh :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, M i j k * J.h3 i j k) = 3 * J.termC := by
    have hvan1 : ∀ v : Fin n → ℝ,
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam i * kroneckerReal i j * v k * J.h3 i j k) = 0 := by
      intro v
      have hr : ∀ i k : Fin n,
          (∑ j : Fin n, J.lam i * kroneckerReal i j * v k * J.h3 i j k) =
            v k * (J.lam i * J.h3 i i k) := by
        intro i k
        calc
          (∑ j : Fin n, J.lam i * kroneckerReal i j * v k * J.h3 i j k)
              = ∑ j : Fin n, kroneckerReal i j * (v k * (J.lam i * J.h3 i j k)) := by
                  refine Finset.sum_congr rfl fun j _ => by ring
          _ = v k * (J.lam i * J.h3 i i k) := sum_kroneckerReal_mul i _
      have hmid : ∀ i : Fin n,
          (∑ j : Fin n, ∑ k : Fin n, J.lam i * kroneckerReal i j * v k * J.h3 i j k) =
            ∑ k : Fin n, v k * (J.lam i * J.h3 i i k) := by
        intro i; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => hr i k
      simp_rw [hmid]
      rw [Finset.sum_comm]
      have hk : ∀ k : Fin n, (∑ i : Fin n, v k * (J.lam i * J.h3 i i k)) = 0 := by
        intro k; rw [← Finset.mul_sum, J.const_scalar_first k, mul_zero]
      simp_rw [hk, Finset.sum_const_zero]
    have hvan2 : ∀ v : Fin n → ℝ,
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal i j * v k * J.h3 i j k) = 0 := by
      intro v
      have hr : ∀ i k : Fin n,
          (∑ j : Fin n, kroneckerReal i j * v k * J.h3 i j k) = v k * J.h3 i i k := by
        intro i k
        calc
          (∑ j : Fin n, kroneckerReal i j * v k * J.h3 i j k)
              = ∑ j : Fin n, kroneckerReal i j * (v k * J.h3 i j k) := by
                  refine Finset.sum_congr rfl fun j _ => by ring
          _ = v k * J.h3 i i k := sum_kroneckerReal_mul i _
      have hmid : ∀ i : Fin n,
          (∑ j : Fin n, ∑ k : Fin n, kroneckerReal i j * v k * J.h3 i j k) =
            ∑ k : Fin n, v k * J.h3 i i k := by
        intro i; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => hr i k
      simp_rw [hmid]
      rw [Finset.sum_comm]
      have hk : ∀ k : Fin n, (∑ i : Fin n, v k * J.h3 i i k) = 0 := by
        intro k; rw [← Finset.mul_sum, J.minimal_covariant_first k, mul_zero]
      simp_rw [hk, Finset.sum_const_zero]
    have hvan_jky :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam j * kroneckerReal j k * y i * J.h3 i j k) = 0 := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam j * kroneckerReal j k * y i * J.h3 i j k)
            = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, J.lam j * kroneckerReal j k * y i * J.h3 j k i := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
                rw [J.h3_perm_jki i j k]
        _ = 0 := hvan1 y
    have hvan_iky :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam i * kroneckerReal i k * y j * J.h3 i j k) = 0 := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam i * kroneckerReal i k * y j * J.h3 i j k)
            = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, J.lam i * kroneckerReal i k * y j * J.h3 i k j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
                rw [J.h3_perm_ikj i j k]
        _ = 0 := hvan1 y
    have hvan_ik_ay :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal i k * (a j * y j) * J.h3 i j k) = 0 := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal i k * (a j * y j) * J.h3 i j k)
            = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, kroneckerReal i k * (a j * y j) * J.h3 i k j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
                rw [J.h3_perm_ikj i j k]
        _ = 0 := hvan2 (fun j => a j * y j)
    have hvan_jk_ay :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal j k * (a i * y i) * J.h3 i j k) = 0 := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal j k * (a i * y i) * J.h3 i j k)
            = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, kroneckerReal j k * (a i * y i) * J.h3 j k i := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
                rw [J.h3_perm_jki i j k]
        _ = 0 := hvan2 (fun i => a i * y i)
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, M i j k * J.h3 i j k) =
          J.termC +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam j * (J.h3 i j k) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam k * (J.h3 i j k) ^ 2) -
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam i * kroneckerReal i j * y k * J.h3 i j k) -
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam j * kroneckerReal j k * y i * J.h3 i j k) -
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam i * kroneckerReal i k * y j * J.h3 i j k) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal i j * (a k * y k) * J.h3 i j k) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal i k * (a j * y j) * J.h3 i j k) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal j k * (a i * y i) * J.h3 i j k) := by
      unfold termC
      dsimp only [M]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, hsum_lam_j, hsum_lam_k, hvan1 y, hvan_jky, hvan_iky,
      hvan2 (fun k => a k * y k), hvan_ik_ay, hvan_jk_ay]
    ring
  -- 2. Squared norm `∑_{i,j,k} M_{ijk}²`
  -- Observe M_{ijk} = L_{ijk} + T_{ijk} where T_{ijk} is in the span of diagonal-delta tensors!
  let L : Fin n → Fin n → Fin n → ℝ := fun i j k => (J.lam i + J.lam j + J.lam k) * J.h3 i j k
  let T : Fin n → Fin n → Fin n → ℝ := fun i j k =>
    -(J.lam i * kroneckerReal i j * y k +
        J.lam j * kroneckerReal j k * y i +
        J.lam i * kroneckerReal i k * y j) +
      (kroneckerReal i j * (a k * y k) +
        kroneckerReal i k * (a j * y j) +
        kroneckerReal j k * (a i * y i))
  have hM_split :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (M i j k) ^ 2) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (L i j k) ^ 2) +
          2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * T i j k) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (T i j k) ^ 2) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    dsimp only [M, L, T]; ring
  have hL2 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (L i j k) ^ 2) = 3 * (J.termA + 2 * J.termB) := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (L i j k) ^ 2) =
          J.termA +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.lam j) ^ 2 * (J.h3 i j k) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.lam k) ^ 2 * (J.h3 i j k) ^ 2) +
            2 * J.termB +
            2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam i * J.lam k * (J.h3 i j k) ^ 2) +
            2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.lam j * J.lam k * (J.h3 i j k) ^ 2) := by
      unfold termA termB
      dsimp only [L]
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, hsum_lam2_j, hsum_lam2_k, hsum_lam_ik, hsum_lam_jk]
    ring
  -- Helper for `∑_{i,j,k} L_{ijk} * (w_i * δ_{ij} * v_k)`:
  have hL_delta :
      ∀ (w v : Fin n → ℝ),
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (w i * kroneckerReal i j * v k)) =
          ∑ k : Fin n, v k * (2 * (∑ i : Fin n, J.lam i * w i * J.h3 i i k) +
            J.lam k * (∑ i : Fin n, w i * J.h3 i i k)) := by
    intro w v
    have hmid : ∀ i : Fin n,
        (∑ j : Fin n, ∑ k : Fin n, L i j k * (w i * kroneckerReal i j * v k)) =
          ∑ k : Fin n, v k * (2 * (J.lam i * w i * J.h3 i i k) + J.lam k * (w i * J.h3 i i k)) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc
        (∑ j : Fin n, L i j k * (w i * kroneckerReal i j * v k))
            = ∑ j : Fin n, kroneckerReal i j *
                ((J.lam i + J.lam j + J.lam k) * J.h3 i j k * w i * v k) := by
                refine Finset.sum_congr rfl fun j _ => by dsimp only [L]; ring
        _ = (J.lam i + J.lam i + J.lam k) * J.h3 i i k * w i * v k := sum_kroneckerReal_mul i _
        _ = v k * (2 * (J.lam i * w i * J.h3 i i k) + J.lam k * (w i * J.h3 i i k)) := by ring
    simp_rw [hmid]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  have hLT :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * T i j k) = -6 * ∑ k : Fin n, J.vecD k * y k := by
    -- Notice L_{ijk} is totally symmetric in (i, j, k)!
    have hL_jki : ∀ i j k : Fin n, L i j k = L j k i := by
      intro i j k; dsimp only [L]; rw [J.h3_perm_jki i j k]; ring
    have hL_ikj : ∀ i j k : Fin n, L i j k = L i k j := by
      intro i j k; dsimp only [L]; rw [J.h3_perm_ikj i j k]; ring
    have h1 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (J.lam i * kroneckerReal i j * y k)) =
          2 * ∑ k : Fin n, J.vecD k * y k := by
      rw [hL_delta J.lam y]
      refine (Finset.sum_congr rfl fun k _ => ?_).trans (Finset.mul_sum ..).symm
      rw [J.const_scalar_first k]
      unfold vecD
      simp only [mul_zero, add_zero, ← sq]; ring
    have h2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (J.lam j * kroneckerReal j k * y i)) =
          2 * ∑ k : Fin n, J.vecD k * y k := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (J.lam j * kroneckerReal j k * y i))
            = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, L j k i * (J.lam j * kroneckerReal j k * y i) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
                rw [hL_jki i j k]
        _ = 2 * ∑ k : Fin n, J.vecD k * y k := h1
    have h3 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (J.lam i * kroneckerReal i k * y j)) =
          2 * ∑ k : Fin n, J.vecD k * y k := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (J.lam i * kroneckerReal i k * y j))
            = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, L i k j * (J.lam i * kroneckerReal i k * y j) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hL_ikj i j k]
        _ = 2 * ∑ k : Fin n, J.vecD k * y k := h1
    have h4 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (kroneckerReal i j * (a k * y k))) = 0 := by
      have hc :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (kroneckerReal i j * (a k * y k))) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * ((1 : ℝ) * kroneckerReal i j * (a k * y k)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      rw [hc, hL_delta (fun _ => 1) (fun k => a k * y k)]
      simp only [mul_one, one_mul, J.const_scalar_first, J.minimal_covariant_first,
        mul_zero, add_zero, Finset.sum_const_zero]
    have h5 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (kroneckerReal i k * (a j * y j))) = 0 := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (kroneckerReal i k * (a j * y j)))
            = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, L i k j * (kroneckerReal i k * (a j * y j)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hL_ikj i j k]
        _ = 0 := h4
    have h6 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (kroneckerReal j k * (a i * y i))) = 0 := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (kroneckerReal j k * (a i * y i)))
            = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, L j k i * (kroneckerReal j k * (a i * y i)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
                rw [hL_jki i j k]
        _ = 0 := h4
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * T i j k) =
          -(∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (J.lam i * kroneckerReal i j * y k)) -
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (J.lam j * kroneckerReal j k * y i)) -
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (J.lam i * kroneckerReal i k * y j)) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (kroneckerReal i j * (a k * y k))) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (kroneckerReal i k * (a j * y j))) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, L i j k * (kroneckerReal j k * (a i * y i))) := by
      dsimp only [T]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, h1, h2, h3, h4, h5, h6]
    ring
  -- Compute `∑_{i,j,k} T_{ijk}²` by noting `T_{ijk} = u_i δ_{ij} y_k + u_j δ_{jk} y_i + u_i δ_{ik} y_j`
  -- where `u_i = a_k`? Wait: `a_k y_k - lam_i y_k` depends on BOTH `i` and `k`!
  -- Let's evaluate `∑_{i,j,k} T_{ijk}²` via two universal 3-index delta-contraction lemmas!
  have hdelta_diag :
      ∀ (p q : Fin n → ℝ),
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (p i * kroneckerReal i j * q k) ^ 2) =
          (∑ i : Fin n, (p i) ^ 2) * (∑ k : Fin n, (q k) ^ 2) := by
    intro p q
    have hkr2 : ∀ i j : Fin n, (kroneckerReal i j) ^ 2 = kroneckerReal i j := by
      intro i j; unfold kroneckerReal; split_ifs <;> norm_num
    have hmid : ∀ i : Fin n,
        (∑ j : Fin n, ∑ k : Fin n, (p i * kroneckerReal i j * q k) ^ 2) =
          (p i) ^ 2 * (∑ k : Fin n, (q k) ^ 2) := by
      intro i
      calc
        (∑ j : Fin n, ∑ k : Fin n, (p i * kroneckerReal i j * q k) ^ 2)
            = ∑ j : Fin n, kroneckerReal i j * ((p i) ^ 2 * (∑ k : Fin n, (q k) ^ 2)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [mul_pow, mul_pow, hkr2 i j]; ring
        _ = (p i) ^ 2 * (∑ k : Fin n, (q k) ^ 2) := sum_kroneckerReal_mul i _
    simp_rw [hmid, ← Finset.sum_mul]
  have hdelta_same :
      ∀ (p1 q1 p2 q2 : Fin n → ℝ),
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (p1 i * kroneckerReal i j * q1 k) * (p2 i * kroneckerReal i j * q2 k)) =
          (∑ i : Fin n, p1 i * p2 i) * (∑ k : Fin n, q1 k * q2 k) := by
    intro p1 q1 p2 q2
    have hkr2 : ∀ i j : Fin n, kroneckerReal i j * kroneckerReal i j = kroneckerReal i j := by
      intro i j; unfold kroneckerReal; split_ifs <;> norm_num
    have hmid : ∀ i : Fin n,
        (∑ j : Fin n, ∑ k : Fin n,
            (p1 i * kroneckerReal i j * q1 k) * (p2 i * kroneckerReal i j * q2 k)) =
          (p1 i * p2 i) * (∑ k : Fin n, q1 k * q2 k) := by
      intro i
      calc
        (∑ j : Fin n, ∑ k : Fin n,
            (p1 i * kroneckerReal i j * q1 k) * (p2 i * kroneckerReal i j * q2 k))
            = ∑ j : Fin n, kroneckerReal i j * ((p1 i * p2 i) * (∑ k : Fin n, q1 k * q2 k)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                have : (p1 i * kroneckerReal i j * q1 k) * (p2 i * kroneckerReal i j * q2 k) =
                    (kroneckerReal i j * kroneckerReal i j) * (p1 i * p2 i * (q1 k * q2 k)) := by ring
                rw [this, hkr2 i j]
        _ = (p1 i * p2 i) * (∑ k : Fin n, q1 k * q2 k) := sum_kroneckerReal_mul i _
    simp_rw [hmid, ← Finset.sum_mul]
  have hdelta_cross :
      ∀ (p1 q1 p2 q2 : Fin n → ℝ),
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (p1 i * kroneckerReal i j * q1 k) * (p2 j * kroneckerReal j k * q2 i)) =
          ∑ k : Fin n, p1 k * q1 k * p2 k * q2 k := by
    intro p1 q1 p2 q2
    have hmid : ∀ i : Fin n,
        (∑ j : Fin n, ∑ k : Fin n,
            (p1 i * kroneckerReal i j * q1 k) * (p2 j * kroneckerReal j k * q2 i)) =
          p1 i * q1 i * p2 i * q2 i := by
      intro i
      have hj : ∀ j : Fin n,
          (∑ k : Fin n, (p1 i * kroneckerReal i j * q1 k) * (p2 j * kroneckerReal j k * q2 i)) =
            kroneckerReal i j * (p1 i * q1 j * p2 j * q2 i) := by
        intro j
        calc
          (∑ k : Fin n, (p1 i * kroneckerReal i j * q1 k) * (p2 j * kroneckerReal j k * q2 i))
              = ∑ k : Fin n, kroneckerReal j k * (kroneckerReal i j * (p1 i * q1 k * p2 j * q2 i)) := by
                  refine Finset.sum_congr rfl fun k _ => by ring
          _ = kroneckerReal i j * (p1 i * q1 j * p2 j * q2 i) := sum_kroneckerReal_mul j _
      simp_rw [hj, sum_kroneckerReal_mul]
    simp_rw [hmid]
  -- Write T_{ijk} = F(i, j, k) + F(j, k, i) + F(i, k, j) where F(u, v, w) = kroneckerReal u v * (a w * y w - J.lam u * y w)
  let F : Fin n → Fin n → Fin n → ℝ := fun u v w =>
    (1 : ℝ) * kroneckerReal u v * (a w * y w) - J.lam u * kroneckerReal u v * y w
  have hF_sym12 : ∀ u v w : Fin n, F u v w = F v u w := by
    intro u v w
    dsimp only [F]
    by_cases h : u = v
    · subst h; rfl
    · have h' : v ≠ u := fun hvu => h hvu.symm
      simp [kroneckerReal, h, h']
  have hF_sq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (F i j k) ^ 2) =
        ∑ k : Fin n, ((n : ℝ) * (a k * y k) ^ 2 + S * (y k) ^ 2) := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (F i j k) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ((1 : ℝ) * kroneckerReal i j * (a k * y k)) ^ 2) -
            2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              ((1 : ℝ) * kroneckerReal i j * (a k * y k)) * (J.lam i * kroneckerReal i j * y k)) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.lam i * kroneckerReal i j * y k) ^ 2) := by
      dsimp only [F]
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) rfl
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, hdelta_diag (fun _ => 1) (fun k => a k * y k),
      hdelta_same (fun _ => 1) (fun k => a k * y k) J.lam y,
      hdelta_diag J.lam y]
    simp only [one_pow, one_mul, J.minimal_trace, zero_mul, mul_zero, sub_zero, J.norm_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hF_cross :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F i j k * F j k i) =
        ∑ k : Fin n, ((a k * y k) ^ 2 - 2 * J.lam k * a k * (y k) ^ 2 + (J.lam k) ^ 2 * (y k) ^ 2) := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F i j k * F j k i) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              ((1 : ℝ) * kroneckerReal i j * (a k * y k)) * ((1 : ℝ) * kroneckerReal j k * (a i * y i))) -
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              ((1 : ℝ) * kroneckerReal i j * (a k * y k)) * (J.lam j * kroneckerReal j k * y i)) -
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              (J.lam i * kroneckerReal i j * y k) * ((1 : ℝ) * kroneckerReal j k * (a i * y i))) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              (J.lam i * kroneckerReal i j * y k) * (J.lam j * kroneckerReal j k * y i)) := by
      dsimp only [F]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hexp,
      hdelta_cross (fun _ => 1) (fun k => a k * y k) (fun _ => 1) (fun i => a i * y i),
      hdelta_cross (fun _ => 1) (fun k => a k * y k) J.lam y,
      hdelta_cross J.lam y (fun _ => 1) (fun i => a i * y i),
      hdelta_cross J.lam y J.lam y]
    simp only [ ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hT2 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (T i j k) ^ 2) =
        3 * ∑ k : Fin n, denom k * (y k) ^ 2 := by
    have hT_eq : ∀ i j k : Fin n, T i j k = F i j k + F j k i + F i k j := by
      intro i j k; dsimp only [T, F]; ring
    simp_rw [hT_eq]
    have hsq2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (F j k i) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (F i j k) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    have hsq3 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (F i k j) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (F i j k) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have hcr2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F i j k * F i k j) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F i j k * F j k i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [hF_sym12 i j k]
    have hcr3 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F j k i * F i k j) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F i j k * F j k i := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F j k i * F i k j)
            = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, F j k i * F k i j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
                rw [hF_sym12 i k j]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F i j k * F j k i := rfl
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (F i j k + F j k i + F i k j) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (F i j k) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (F j k i) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (F i k j) ^ 2) +
            2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F i j k * F j k i) +
            2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F i j k * F i k j) +
            2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, F j k i * F i k j) := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, hsq2, hsq3, hcr2, hcr3, hF_sq, hF_cross]
    have hcomb :
        3 * (∑ k : Fin n, ((n : ℝ) * (a k * y k) ^ 2 + S * (y k) ^ 2)) +
            6 * (∑ k : Fin n, ((a k * y k) ^ 2 - 2 * J.lam k * a k * (y k) ^ 2 + (J.lam k) ^ 2 * (y k) ^ 2)) =
          3 * ∑ k : Fin n, denom k * (y k) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [a, denom]
      field_simp [hn2_ne]
      ring
    linarith
  have hM2 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (M i j k) ^ 2) =
        3 * (J.termA + 2 * J.termB - 4 * ∑ k : Fin n, (J.vecD k) ^ 2 / denom k) := by
    rw [hM_split, hL2, hLT, hT2]
    have hy_simp :
        -12 * (∑ k : Fin n, J.vecD k * y k) + 3 * (∑ k : Fin n, denom k * (y k) ^ 2) =
          -12 * ∑ k : Fin n, (J.vecD k) ^ 2 / denom k := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd := hdenom_ne k
      dsimp only [y]
      field_simp [hd]
      ring
    linarith
  -- Apply Cauchy–Schwarz on `Fin n × Fin n × Fin n`!
  have hcs :=
    sq_sum_mul_le_sum_sq_mul_sum_sq (Finset.univ : Finset (Fin n × Fin n × Fin n))
      (fun p => M p.1 p.2.1 p.2.2) (fun p => J.h3 p.1 p.2.1 p.2.2)
  have hprod1 :
      (∑ p : Fin n × Fin n × Fin n, M p.1 p.2.1 p.2.2 * J.h3 p.1 p.2.1 p.2.2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, M i j k * J.h3 i j k := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
  have hprod2 :
      (∑ p : Fin n × Fin n × Fin n, (M p.1 p.2.1 p.2.2) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (M i j k) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
  have hprod3 :
      (∑ p : Fin n × Fin n × Fin n, (J.h3 p.1 p.2.1 p.2.2) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.h3 i j k) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
  rw [hprod1, hprod2, hprod3, hMh, hM2, sum_h3_sq_eq J] at hcs
  dsimp only [denom] at hcs
  linarith

/-! ## Frobenius Gram-Matrix Spectral Projection Inequalities (Generalized Lemma 2.3) -/

/-- **Frobenius Gram-Matrix Weighted Projection Inequality (`(2.16)`)**:
for any `CSCMinimalHypersurfaceJet n S` with `0 < n`, `0 < S`, and any vector `w : Fin n → ℝ`,
`((n + 2) S ∑_{i,j} (∑_k h_{ijk} w_k)² + 2 n ∑_{i,j} (∑_k h_{ijk} λ_k w_k)²) ≤ n (S - n) S² ∑_k w_k²`. -/
theorem gram_weighted_projection_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (w : Fin n → ℝ) :
    ((n : ℝ) + 2) * S * (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) +
        2 * (n : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * w k) i j) ^ 2) ≤
      (n : ℝ) * (S - (n : ℝ)) * S ^ 2 * (∑ k : Fin n, (w k) ^ 2) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS0 : S ≠ 0 := ne_of_gt hS
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of J.gramG
  have hG : G.IsHermitian := by
    ext k l
    simp only [Matrix.conjTranspose_apply, star_trivial, G, Matrix.of_apply, gramG]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  let U : Matrix (Fin n) (Fin n) ℝ := (hG.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let g : Fin n → ℝ := hG.eigenvalues
  let uVec : Fin n → Fin n → ℝ := fun a k => U k a
  have hUtU : Uᵀ * U = 1 := by
    have h : star U * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUUt : U * Uᵀ = 1 := by
    have h : U * star U = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hu_orth : ∀ a b : Fin n, (∑ k : Fin n, uVec a k * uVec b k) = kroneckerReal a b := by
    intro a b
    have hentry := congrFun (congrFun hUtU a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, kroneckerReal, uVec, U]
      using hentry
  have hu_comp : ∀ k l : Fin n, (∑ a : Fin n, uVec a k * uVec a l) = kroneckerReal k l := by
    intro k l
    have hentry := congrFun (congrFun hUUt k) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, kroneckerReal, uVec, U]
      using hentry
  have hu_eig : ∀ a k : Fin n, (∑ l : Fin n, J.gramG k l * uVec a l) = g a * uVec a k := by
    intro a k
    have hmv := congrFun (hG.mulVec_eigenvectorBasis a) k
    simpa [Matrix.mulVec, dotProduct, G, g, uVec, U] using hmv
  -- Parseval identity for `uVec`
  have hParseval : ∀ v : Fin n → ℝ,
      (∑ a : Fin n, (∑ k : Fin n, v k * uVec a k) ^ 2) = ∑ k : Fin n, (v k) ^ 2 := by
    intro v
    calc
      (∑ a : Fin n, (∑ k : Fin n, v k * uVec a k) ^ 2)
          = ∑ a : Fin n, ∑ k : Fin n, ∑ l : Fin n, v k * v l * (uVec a k * uVec a l) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k : Fin n, ∑ l : Fin n, v k * v l * (∑ a : Fin n, uVec a k * uVec a l) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum]
      _ = ∑ k : Fin n, (v k) ^ 2 := by
            simp_rw [hu_comp]
            refine Finset.sum_congr rfl fun k _ => ?_
            calc
              (∑ l : Fin n, v k * v l * kroneckerReal k l)
                  = ∑ l : Fin n, kroneckerReal k l * (v k * v l) := by
                      refine Finset.sum_congr rfl fun l _ => by ring
              _ = v k * v k := sum_kroneckerReal_mul k _
              _ = (v k) ^ 2 := by ring
  -- Frobenius orthogonality of `B(u_a)` and `B(u_b)`: `⟨B(u_a), B(u_b)⟩ = g_b δ_{ab}`
  have hB_orth : ∀ a b : Fin n,
      (∑ i : Fin n, ∑ j : Fin n, J.matB (uVec a) i j * J.matB (uVec b) i j) =
        g b * kroneckerReal a b := by
    intro a b
    calc
      (∑ i : Fin n, ∑ j : Fin n, J.matB (uVec a) i j * J.matB (uVec b) i j)
          = ∑ k : Fin n, uVec a k * (∑ l : Fin n, J.gramG k l * uVec b l) := by
              unfold matB gramG
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => by ring
      _ = g b * (∑ k : Fin n, uVec a k * uVec b k) := by
            simp_rw [hu_eig b]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = g b * kroneckerReal a b := by rw [hu_orth a b]
  have hg_nonneg : ∀ a : Fin n, 0 ≤ g a := by
    intro a
    have hself := hB_orth a a
    rw [kroneckerReal_self, mul_one] at hself
    rw [← hself]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by rw [← sq]; exact sq_nonneg _
  -- Spectral expansion of `|B(v)|² = ∑_a g_a ⟨v, u_a⟩²` and `∑_a g_a = (S - n) S`
  have hB_norm_spec : ∀ v : Fin n → ℝ,
      (∑ i : Fin n, ∑ j : Fin n, (J.matB v i j) ^ 2) =
        ∑ a : Fin n, g a * (∑ k : Fin n, v k * uVec a k) ^ 2 := by
    intro v
    set ca : Fin n → ℝ := fun a => ∑ l : Fin n, v l * uVec a l
    have hv_exp : ∀ i j : Fin n,
        J.matB v i j = ∑ a : Fin n, ca a * J.matB (uVec a) i j := by
      intro i j
      dsimp only [ca]
      unfold matB
      calc
        (∑ k : Fin n, J.h3 i j k * v k)
            = ∑ k : Fin n, J.h3 i j k * (∑ l : Fin n, kroneckerReal k l * v l) := by
                refine Finset.sum_congr rfl fun k _ => by rw [sum_kroneckerReal_mul]
        _ = ∑ k : Fin n, J.h3 i j k * (∑ l : Fin n, (∑ a : Fin n, uVec a k * uVec a l) * v l) := by
              simp_rw [hu_comp]
        _ = ∑ a : Fin n, (∑ l : Fin n, v l * uVec a l) * (∑ k : Fin n, J.h3 i j k * uVec a k) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun k _ => by ring
    calc
      (∑ i : Fin n, ∑ j : Fin n, (J.matB v i j) ^ 2)
          = ∑ a : Fin n, ∑ b : Fin n,
              ca a * ca b *
                (∑ i : Fin n, ∑ j : Fin n, J.matB (uVec a) i j * J.matB (uVec b) i j) := by
              simp_rw [hv_exp, sq, Finset.sum_mul, Finset.mul_sum]
              refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ a : Fin n, g a * (∑ k : Fin n, v k * uVec a k) ^ 2 := by
            simp_rw [hB_orth]
            refine Finset.sum_congr rfl fun a _ => ?_
            calc
              (∑ b : Fin n, ca a * ca b * (g b * kroneckerReal a b))
                  = ∑ b : Fin n, kroneckerReal a b * (g b * ca a * ca b) := by
                      refine Finset.sum_congr rfl fun b _ => by ring
              _ = g a * ca a * ca a := sum_kroneckerReal_mul a _
              _ = g a * (∑ k : Fin n, v k * uVec a k) ^ 2 := by dsimp only [ca]; ring
  have hsum_g : (∑ a : Fin n, g a) = S * (S - (n : ℝ)) := by
    calc
      (∑ a : Fin n, g a)
          = ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, (J.matB (uVec a) i j) ^ 2 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have hself := hB_orth a a
              rw [kroneckerReal_self, mul_one] at hself
              rw [← hself]; simp_rw [sq]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, (∑ k : Fin n, J.h3 i j k * uVec a k) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            rfl
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.h3 i j k) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => hParseval (J.h3 i j)
      _ = S * (S - (n : ℝ)) := sum_h3_sq_eq J
  -- Define `m a b = ⟨B(u_b) w, u_a⟩ = ∑_{i,j} B(u_b)_{ij} w_j u_{a,i}`
  let m : Fin n → Fin n → ℝ := fun a b =>
    ∑ i : Fin n, ∑ j : Fin n, J.matB (uVec b) i j * (uVec a i * w j)
  have hm_symm : ∀ a b : Fin n, m a b = m b a := by
    intro a b
    dsimp only [m]
    unfold matB
    calc
      (∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, J.h3 i j k * uVec b k) * (uVec a i * w j))
          = ∑ k : Fin n, ∑ j : Fin n, (∑ i : Fin n, J.h3 k j i * uVec a i) * (uVec b k * w j) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun i _ => ?_
              rw [J.h3_perm_kji i j k]; ring
      _ = ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, J.h3 i j k * uVec a k) * (uVec b i * w j) := rfl
  have hm_eq_Bw : ∀ a b : Fin n,
      m a b = ∑ i : Fin n, ∑ j : Fin n, J.matB w i j * (uVec a i * uVec b j) := by
    intro a b
    dsimp only [m]
    unfold matB
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [J.h3_perm_ikj i j k]; ring
  have hm_zero_of_g_zero : ∀ a b : Fin n, g b = 0 → m a b = 0 := by
    intro a b hgb
    have hB0 : ∀ i j : Fin n, J.matB (uVec b) i j = 0 := by
      intro i j
      have hself := hB_orth b b
      rw [kroneckerReal_self, mul_one, hgb] at hself
      simp_rw [← sq] at hself
      have h1 : (J.matB (uVec b) i j) ^ 2 ≤ ∑ q : Fin n, (J.matB (uVec b) i q) ^ 2 :=
        Finset.single_le_sum (f := fun q => (J.matB (uVec b) i q) ^ 2)
          (fun q _ => sq_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ q : Fin n, (J.matB (uVec b) i q) ^ 2) ≤
          ∑ p : Fin n, ∑ q : Fin n, (J.matB (uVec b) p q) ^ 2 :=
        Finset.single_le_sum (f := fun p => ∑ q : Fin n, (J.matB (uVec b) p q) ^ 2)
          (fun p _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hle : (J.matB (uVec b) i j) ^ 2 ≤ 0 := by linarith [le_trans h1 h2, hself]
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    dsimp only [m]
    simp [hB0]
  -- Double Parseval: `∑_{a,b} (m a b)² = ∑_{i,j} B(w)_{ij}²`
  have hm_parseval :
      (∑ a : Fin n, ∑ b : Fin n, (m a b) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2 := by
    simp_rw [hm_eq_Bw]
    have hrow : ∀ a : Fin n,
        (∑ b : Fin n, (∑ i : Fin n, ∑ j : Fin n, J.matB w i j * (uVec a i * uVec b j)) ^ 2) =
          ∑ j : Fin n, (∑ i : Fin n, J.matB w i j * uVec a i) ^ 2 := by
      intro a
      have hrew : ∀ b : Fin n,
          (∑ i : Fin n, ∑ j : Fin n, J.matB w i j * (uVec a i * uVec b j)) =
            ∑ j : Fin n, (∑ i : Fin n, J.matB w i j * uVec a i) * uVec b j := by
        intro b
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hrew]
      exact hParseval (fun j => ∑ i : Fin n, J.matB w i j * uVec a i)
    simp_rw [hrow]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ => hParseval (fun i => J.matB w i j)).trans ?_
    rw [Finset.sum_comm]
  -- Bessel inequality on `S_a = (1/2)(w ⊗ u_a + u_a ⊗ w)` against `{I / √n, h / √S, B(u_b) / √g_b}` (`(2.18)`)
  let qTerm : Fin n → Fin n → ℝ := fun a b => if g b = 0 then 0 else (m a b) ^ 2 / g b
  have hBessel : ∀ a : Fin n,
      (1 / (n : ℝ)) * (∑ k : Fin n, w k * uVec a k) ^ 2 +
        (1 / S) * (∑ k : Fin n, (J.lam k * w k) * uVec a k) ^ 2 +
        (∑ b : Fin n, qTerm a b) ≤
        (1 / 2) * (∑ k : Fin n, (w k) ^ 2) + (1 / 2) * (∑ k : Fin n, w k * uVec a k) ^ 2 := by
    intro a
    let cI : ℝ := (∑ k : Fin n, w k * uVec a k) / (n : ℝ)
    let cH : ℝ := (∑ k : Fin n, (J.lam k * w k) * uVec a k) / S
    let cB : Fin n → ℝ := fun b => if g b = 0 then 0 else m a b / g b
    let Smat : Fin n → Fin n → ℝ := fun i j => (1 / 2) * (w i * uVec a j + uVec a i * w j)
    let Pmat : Fin n → Fin n → ℝ := fun i j =>
      cI * kroneckerReal i j + cH * (J.lam i * kroneckerReal i j) +
        ∑ b : Fin n, cB b * J.matB (uVec b) i j
    -- Check `⟨Smat, Pmat⟩ = |Pmat|²`
    have hB_tr1 : ∀ v : Fin n → ℝ, (∑ i : Fin n, ∑ j : Fin n, kroneckerReal i j * J.matB v i j) = 0 := by
      intro v
      have hr : ∀ i : Fin n, (∑ j : Fin n, kroneckerReal i j * J.matB v i j) = J.matB v i i :=
        fun i => sum_kroneckerReal_mul i _
      simp_rw [hr]
      unfold matB
      rw [Finset.sum_comm]
      have hk : ∀ k : Fin n, (∑ i : Fin n, J.h3 i i k * v k) = 0 := by
        intro k; rw [← Finset.sum_mul, J.minimal_covariant_first k, zero_mul]
      simp_rw [hk, Finset.sum_const_zero]
    have hB_trH : ∀ v : Fin n → ℝ,
        (∑ i : Fin n, ∑ j : Fin n, (J.lam i * kroneckerReal i j) * J.matB v i j) = 0 := by
      intro v
      have hr : ∀ i : Fin n,
          (∑ j : Fin n, (J.lam i * kroneckerReal i j) * J.matB v i j) = J.lam i * J.matB v i i := by
        intro i
        calc
          (∑ j : Fin n, (J.lam i * kroneckerReal i j) * J.matB v i j)
              = ∑ j : Fin n, kroneckerReal i j * (J.lam i * J.matB v i j) := by
                  refine Finset.sum_congr rfl fun j _ => by ring
          _ = J.lam i * J.matB v i i := sum_kroneckerReal_mul i _
      simp_rw [hr]
      unfold matB
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hk : ∀ k : Fin n, (∑ i : Fin n, J.lam i * (J.h3 i i k * v k)) = 0 := by
        intro k
        have : (∑ i : Fin n, J.lam i * (J.h3 i i k * v k)) =
            (∑ i : Fin n, J.lam i * J.h3 i i k) * v k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, J.const_scalar_first k, zero_mul]
      simp_rw [hk, Finset.sum_const_zero]
    have hS_norm :
        (∑ i : Fin n, ∑ j : Fin n, (Smat i j) ^ 2) =
          (1 / 2) * (∑ k : Fin n, (w k) ^ 2) + (1 / 2) * (∑ k : Fin n, w k * uVec a k) ^ 2 := by
      have hu_unit : (∑ j : Fin n, (uVec a j) ^ 2) = 1 := by
        simpa [sq, kroneckerReal_self] using hu_orth a a
      have hexp :
          (∑ i : Fin n, ∑ j : Fin n, (Smat i j) ^ 2) =
            (1 / 4) * ((∑ i : Fin n, (w i) ^ 2) * (∑ j : Fin n, (uVec a j) ^ 2)) +
              (1 / 4) * ((∑ i : Fin n, (uVec a i) ^ 2) * (∑ j : Fin n, (w j) ^ 2)) +
              (1 / 2) * ((∑ i : Fin n, w i * uVec a i) * (∑ j : Fin n, w j * uVec a j)) := by
        dsimp only [Smat]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, hu_unit]
      ring
    have hSP :
        (∑ i : Fin n, ∑ j : Fin n, Smat i j * Pmat i j) =
          (1 / (n : ℝ)) * (∑ k : Fin n, w k * uVec a k) ^ 2 +
            (1 / S) * (∑ k : Fin n, (J.lam k * w k) * uVec a k) ^ 2 +
            (∑ b : Fin n, qTerm a b) := by
      have hSI : (∑ i : Fin n, ∑ j : Fin n, Smat i j * kroneckerReal i j) =
          ∑ k : Fin n, w k * uVec a k := by
        have hr : ∀ i : Fin n, (∑ j : Fin n, Smat i j * kroneckerReal i j) = w i * uVec a i := by
          intro i
          calc
            (∑ j : Fin n, Smat i j * kroneckerReal i j)
                = ∑ j : Fin n, kroneckerReal i j * Smat i j := by
                    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
            _ = Smat i i := sum_kroneckerReal_mul i _
            _ = w i * uVec a i := by dsimp only [Smat]; ring
        simp_rw [hr]
      have hSH : (∑ i : Fin n, ∑ j : Fin n, Smat i j * (J.lam i * kroneckerReal i j)) =
          ∑ k : Fin n, (J.lam k * w k) * uVec a k := by
        have hr : ∀ i : Fin n,
            (∑ j : Fin n, Smat i j * (J.lam i * kroneckerReal i j)) =
              (J.lam i * w i) * uVec a i := by
          intro i
          calc
            (∑ j : Fin n, Smat i j * (J.lam i * kroneckerReal i j))
                = ∑ j : Fin n, kroneckerReal i j * (J.lam i * Smat i j) := by
                    refine Finset.sum_congr rfl fun j _ => by ring
            _ = J.lam i * Smat i i := sum_kroneckerReal_mul i _
            _ = (J.lam i * w i) * uVec a i := by dsimp only [Smat]; ring
        simp_rw [hr]
      have hSB : ∀ b : Fin n,
          (∑ i : Fin n, ∑ j : Fin n, Smat i j * J.matB (uVec b) i j) = m a b := by
        intro b
        have hBsym : ∀ i j : Fin n, J.matB (uVec b) i j = J.matB (uVec b) j i := by
          intro i j; unfold matB
          refine Finset.sum_congr rfl fun k _ => by rw [J.h3_perm_jik i j k]
        have hhalf1 :
            (∑ i : Fin n, ∑ j : Fin n, (w i * uVec a j) * J.matB (uVec b) i j) = m a b := by
          rw [Finset.sum_comm]
          dsimp only [m]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hBsym i j]; ring
        have hhalf2 :
            (∑ i : Fin n, ∑ j : Fin n, (uVec a i * w j) * J.matB (uVec b) i j) = m a b := by
          dsimp only [m]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hexp :
            (∑ i : Fin n, ∑ j : Fin n, Smat i j * J.matB (uVec b) i j) =
              (1 / 2) * (∑ i : Fin n, ∑ j : Fin n, (w i * uVec a j) * J.matB (uVec b) i j) +
                (1 / 2) * (∑ i : Fin n, ∑ j : Fin n, (uVec a i * w j) * J.matB (uVec b) i j) := by
          dsimp only [Smat]
          simp only [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hexp, hhalf1, hhalf2]; ring
      have hexp :
          (∑ i : Fin n, ∑ j : Fin n, Smat i j * Pmat i j) =
            cI * (∑ i : Fin n, ∑ j : Fin n, Smat i j * kroneckerReal i j) +
              cH * (∑ i : Fin n, ∑ j : Fin n, Smat i j * (J.lam i * kroneckerReal i j)) +
              ∑ b : Fin n, cB b * (∑ i : Fin n, ∑ j : Fin n, Smat i j * J.matB (uVec b) i j) := by
        dsimp only [Pmat]
        simp_rw [Finset.mul_sum]
        have hcommB :
            (∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, Smat i j * (cB b * J.matB (uVec b) i j)) =
              ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n, Smat i j * (cB b * J.matB (uVec b) i j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        have hinnerB :
            (∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, cB b * (Smat i j * J.matB (uVec b) i j)) =
              ∑ i : Fin n, ∑ j : Fin n, Smat i j * (∑ b : Fin n, cB b * J.matB (uVec b) i j) := by
          calc
            (∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, cB b * (Smat i j * J.matB (uVec b) i j))
                = ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, Smat i j * (cB b * J.matB (uVec b) i j) := by
                    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
                      Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n, Smat i j * (cB b * J.matB (uVec b) i j) := hcommB
            _ = ∑ i : Fin n, ∑ j : Fin n, Smat i j * (∑ b : Fin n, cB b * J.matB (uVec b) i j) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                    rw [← Finset.mul_sum]
        rw [hinnerB]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, hSI, hSH]
      simp_rw [hSB]
      have hcB_eq : (∑ b : Fin n, cB b * m a b) = ∑ b : Fin n, qTerm a b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [cB, qTerm]
        split_ifs with hgb
        · ring
        · field_simp [hgb]
      rw [hcB_eq]
      dsimp only [cI, cH]
      field_simp [hn0, hS0]
    -- Also `|Pmat|²` equals the same RHS!
    have hP_norm :
        (∑ i : Fin n, ∑ j : Fin n, (Pmat i j) ^ 2) =
          (1 / (n : ℝ)) * (∑ k : Fin n, w k * uVec a k) ^ 2 +
            (1 / S) * (∑ k : Fin n, (J.lam k * w k) * uVec a k) ^ 2 +
            (∑ b : Fin n, qTerm a b) := by
      -- Pairwise Frobenius norms of `A_i j = cI δ + cH lam δ` and `D_i j = ∑_b cB b B(u_b)`
      let Amat : Fin n → Fin n → ℝ := fun i j =>
        cI * kroneckerReal i j + cH * (J.lam i * kroneckerReal i j)
      let Dmat : Fin n → Fin n → ℝ := fun i j =>
        ∑ b : Fin n, cB b * J.matB (uVec b) i j
      have hAD_orth : (∑ i : Fin n, ∑ j : Fin n, Amat i j * Dmat i j) = 0 := by
        have hswap :
            (∑ i : Fin n, ∑ j : Fin n, Amat i j * Dmat i j) =
              ∑ b : Fin n,
                (cB b * cI * (∑ i : Fin n, ∑ j : Fin n, kroneckerReal i j * J.matB (uVec b) i j) +
                  cB b * cH * (∑ i : Fin n, ∑ j : Fin n, (J.lam i * kroneckerReal i j) * J.matB (uVec b) i j)) := by
          dsimp only [Amat, Dmat]
          simp_rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hswap]
        simp_rw [hB_tr1, hB_trH, mul_zero, add_zero, Finset.sum_const_zero]
      have hA_norm :
          (∑ i : Fin n, ∑ j : Fin n, (Amat i j) ^ 2) =
            (1 / (n : ℝ)) * (∑ k : Fin n, w k * uVec a k) ^ 2 +
              (1 / S) * (∑ k : Fin n, (J.lam k * w k) * uVec a k) ^ 2 := by
        have hkr2 : ∀ i j : Fin n, (kroneckerReal i j) ^ 2 = kroneckerReal i j := by
          intro i j; unfold kroneckerReal; split_ifs <;> norm_num
        have hr : ∀ i : Fin n,
            (∑ j : Fin n, (Amat i j) ^ 2) = (cI + cH * J.lam i) ^ 2 := by
          intro i
          calc
            (∑ j : Fin n, (Amat i j) ^ 2)
                = ∑ j : Fin n, kroneckerReal i j * (cI + cH * J.lam i) ^ 2 := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    dsimp only [Amat]
                    have : (cI * kroneckerReal i j + cH * (J.lam i * kroneckerReal i j)) ^ 2 =
                        (kroneckerReal i j) ^ 2 * (cI + cH * J.lam i) ^ 2 := by ring
                    rw [this, hkr2 i j]
            _ = (cI + cH * J.lam i) ^ 2 := sum_kroneckerReal_mul i _
        simp_rw [hr]
        have hexp :
            (∑ i : Fin n, (cI + cH * J.lam i) ^ 2) =
              (∑ _ : Fin n, cI ^ 2) + 2 * cI * cH * (∑ i : Fin n, J.lam i) +
                cH ^ 2 * (∑ i : Fin n, (J.lam i) ^ 2) := by
          simp only [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hexp, J.minimal_trace, J.norm_sq]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [cI, cH]
        field_simp [hn0, hS0]; ring
      have hD_norm :
          (∑ i : Fin n, ∑ j : Fin n, (Dmat i j) ^ 2) = ∑ b : Fin n, qTerm a b := by
        calc
          (∑ i : Fin n, ∑ j : Fin n, (Dmat i j) ^ 2)
              = ∑ p : Fin n, ∑ q : Fin n, cB p * cB q *
                  (∑ i : Fin n, ∑ j : Fin n, J.matB (uVec p) i j * J.matB (uVec q) i j) := by
                  dsimp only [Dmat]
                  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
                  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
                  rw [Finset.sum_comm]
                  refine (Finset.sum_congr rfl fun p _ =>
                    Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun q _ =>
                    Finset.sum_congr rfl fun i _ =>
                      Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ p : Fin n, (cB p) ^ 2 * g p := by
                simp_rw [hB_orth]
                refine Finset.sum_congr rfl fun p _ => ?_
                calc
                  (∑ q : Fin n, cB p * cB q * (g q * kroneckerReal p q))
                      = ∑ q : Fin n, kroneckerReal p q * (cB p * cB q * g q) := by
                          refine Finset.sum_congr rfl fun q _ => by ring
                  _ = cB p * cB p * g p := sum_kroneckerReal_mul p _
                  _ = (cB p) ^ 2 * g p := by ring
          _ = ∑ b : Fin n, qTerm a b := by
                refine Finset.sum_congr rfl fun b _ => ?_
                dsimp only [cB, qTerm]
                split_ifs with hgb
                · ring
                · field_simp [hgb]
      have hP_split :
          (∑ i : Fin n, ∑ j : Fin n, (Pmat i j) ^ 2) =
            (∑ i : Fin n, ∑ j : Fin n, (Amat i j) ^ 2) +
              2 * (∑ i : Fin n, ∑ j : Fin n, Amat i j * Dmat i j) +
              (∑ i : Fin n, ∑ j : Fin n, (Dmat i j) ^ 2) := by
        have hP_eq : ∀ i j : Fin n, Pmat i j = Amat i j + Dmat i j := fun _ _ => rfl
        simp_rw [hP_eq]
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hP_split, hA_norm, hAD_orth, hD_norm]; ring
    have hR_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (Smat i j - Pmat i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hR_exp :
        (∑ i : Fin n, ∑ j : Fin n, (Smat i j - Pmat i j) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, (Smat i j) ^ 2) -
            2 * (∑ i : Fin n, ∑ j : Fin n, Smat i j * Pmat i j) +
            (∑ i : Fin n, ∑ j : Fin n, (Pmat i j) ^ 2) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hR_exp, hS_norm, hSP, hP_norm] at hR_nonneg
    linarith
  -- Pointwise `(a, b)` AM–GM symmetrization: `2 (m a b)² ≤ g a * qTerm a b + g b * qTerm b a`
  have hsym_pair : ∀ a b : Fin n,
      2 * (m a b) ^ 2 ≤ g a * qTerm a b + g b * qTerm b a := by
    intro a b
    dsimp only [qTerm]
    by_cases hga : g a = 0
    · have hm0 : m a b = 0 := by rw [hm_symm a b]; exact hm_zero_of_g_zero b a hga
      simp [hga, hm0]
    · by_cases hgb : g b = 0
      · have hm0 : m a b = 0 := hm_zero_of_g_zero a b hgb
        simp [hgb, hm0]
      · simp only [hga, hgb, ↓reduceIte]
        have hga_pos : 0 < g a := lt_of_le_of_ne (hg_nonneg a) (Ne.symm hga)
        have hgb_pos : 0 < g b := lt_of_le_of_ne (hg_nonneg b) (Ne.symm hgb)
        rw [hm_symm b a]
        have hdiff :
            (g a * ((m a b) ^ 2 / g b) + g b * ((m a b) ^ 2 / g a)) - 2 * (m a b) ^ 2 =
              ((g a - g b) ^ 2 / (g a * g b)) * (m a b) ^ 2 := by
          field_simp [hga, hgb]; ring
        have hnn : 0 ≤ ((g a - g b) ^ 2 / (g a * g b)) * (m a b) ^ 2 :=
          mul_nonneg (div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hga_pos hgb_pos))) (sq_nonneg _)
        linarith
  have hsum_qTerm :
      (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) ≤
        ∑ a : Fin n, g a * (∑ b : Fin n, qTerm a b) := by
    have hsum2 :
        2 * (∑ a : Fin n, ∑ b : Fin n, (m a b) ^ 2) ≤
          ∑ a : Fin n, ∑ b : Fin n, (g a * qTerm a b + g b * qTerm b a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => hsym_pair a b
    have hsplit_rhs :
        (∑ a : Fin n, ∑ b : Fin n, (g a * qTerm a b + g b * qTerm b a)) =
          2 * (∑ a : Fin n, g a * (∑ b : Fin n, qTerm a b)) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcomm :
          (∑ a : Fin n, ∑ b : Fin n, g b * qTerm b a) =
            ∑ a : Fin n, g a * (∑ b : Fin n, qTerm a b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum]
      rw [hcomm]; ring
    rw [hm_parseval, hsplit_rhs] at hsum2
    linarith
  -- Multiply `hBessel a` by `g a ≥ 0` and sum over `a`!
  have hsum_Bessel :
      (∑ a : Fin n, g a * ((1 / (n : ℝ)) * (∑ k : Fin n, w k * uVec a k) ^ 2 +
          (1 / S) * (∑ k : Fin n, (J.lam k * w k) * uVec a k) ^ 2 +
          (∑ b : Fin n, qTerm a b))) ≤
        ∑ a : Fin n, g a * ((1 / 2) * (∑ k : Fin n, (w k) ^ 2) +
          (1 / 2) * (∑ k : Fin n, w k * uVec a k) ^ 2) :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hBessel a) (hg_nonneg a)
  have hlhs_rw :
      (∑ a : Fin n, g a * ((1 / (n : ℝ)) * (∑ k : Fin n, w k * uVec a k) ^ 2 +
          (1 / S) * (∑ k : Fin n, (J.lam k * w k) * uVec a k) ^ 2 +
          (∑ b : Fin n, qTerm a b))) =
        (1 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) +
          (1 / S) * (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * w k) i j) ^ 2) +
          (∑ a : Fin n, g a * (∑ b : Fin n, qTerm a b)) := by
    rw [hB_norm_spec w, hB_norm_spec (fun k => J.lam k * w k)]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hrhs_rw :
      (∑ a : Fin n, g a * ((1 / 2) * (∑ k : Fin n, (w k) ^ 2) +
          (1 / 2) * (∑ k : Fin n, w k * uVec a k) ^ 2)) =
        (1 / 2) * (S * (S - (n : ℝ))) * (∑ k : Fin n, (w k) ^ 2) +
          (1 / 2) * (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) := by
    calc
      (∑ a : Fin n, g a * ((1 / 2) * (∑ k : Fin n, (w k) ^ 2) +
          (1 / 2) * (∑ k : Fin n, w k * uVec a k) ^ 2))
          = (∑ a : Fin n, g a * ((1 / 2) * (∑ k : Fin n, (w k) ^ 2))) +
              (∑ a : Fin n, (1 / 2) * (g a * (∑ k : Fin n, w k * uVec a k) ^ 2)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => by ring
      _ = (∑ a : Fin n, g a) * ((1 / 2) * (∑ k : Fin n, (w k) ^ 2)) +
            (1 / 2) * (∑ a : Fin n, g a * (∑ k : Fin n, w k * uVec a k) ^ 2) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (1 / 2) * (S * (S - (n : ℝ))) * (∑ k : Fin n, (w k) ^ 2) +
            (1 / 2) * (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) := by
            rw [hsum_g, ← hB_norm_spec w]; ring
  rw [hlhs_rw, hrhs_rw] at hsum_Bessel
  have hcomb :
      (((n : ℝ) + 2) / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) +
          (1 / S) * (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * w k) i j) ^ 2) ≤
        (1 / 2) * (S * (S - (n : ℝ))) * (∑ k : Fin n, (w k) ^ 2) := by
    have hcoef :
        (1 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) -
            (1 / 2) * (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) =
          (((n : ℝ) + 2) / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) := by
      field_simp [hn0]; ring
    linarith [hsum_Bessel, hsum_qTerm, hcoef]
  have hscale : 0 < 2 * (n : ℝ) * S := mul_pos (mul_pos zero_lt_two hn_pos_r) hS
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hscale)
  have hlhs_fin :
      (2 * (n : ℝ) * S) *
          ((((n : ℝ) + 2) / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) +
            (1 / S) * (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * w k) i j) ^ 2)) =
        ((n : ℝ) + 2) * S * (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) +
          2 * (n : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * w k) i j) ^ 2) := by
    field_simp [hn0, hS0]
  have hrhs_fin :
      (2 * (n : ℝ) * S) * ((1 / 2) * (S * (S - (n : ℝ))) * (∑ k : Fin n, (w k) ^ 2)) =
        (n : ℝ) * (S - (n : ℝ)) * S ^ 2 * (∑ k : Fin n, (w k) ^ 2) := by
    ring
  linarith [hmul, hlhs_fin, hrhs_fin]

/-! ### General-`μ` Gradient Orthogonality Consequences `(2.17)`, `(2.19)`, `(3.17)`, `(3.18)` -/

/-- Under the critical-gradient condition `∀ k, ∑_i q_{μ, i} h_{iik} = 0`, any linear combination
`∑_k w_k D_k` satisfies `∑_k w_k D_k = S ∑_i (φ_{*,μ})_i (∑_k h_{iik} w_k)`. -/
theorem inner_vecD_eq_phiStarMu {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (μ : ℝ)
    (hGrad : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0)
    (w : Fin n → ℝ) :
    (∑ k : Fin n, w k * J.vecD k) =
      S * ∑ i : Fin n, J.phiStarMuVec μ i * (∑ k : Fin n, J.h3 i i k * w k) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hS0 : S ≠ 0 := ne_of_gt hS
  let hw : Fin n → ℝ := fun i => ∑ k : Fin n, J.h3 i i k * w k
  have hsum_hw : (∑ i : Fin n, hw i) = 0 := by
    dsimp only [hw]
    rw [Finset.sum_comm]
    have hk : ∀ k : Fin n, (∑ i : Fin n, J.h3 i i k * w k) = 0 := by
      intro k; rw [← Finset.sum_mul, J.minimal_covariant_first k, zero_mul]
    simp_rw [hk, Finset.sum_const_zero]
  have hlam_hw : (∑ i : Fin n, J.lam i * hw i) = 0 := by
    dsimp only [hw]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hk : ∀ k : Fin n, (∑ i : Fin n, J.lam i * (J.h3 i i k * w k)) = 0 := by
      intro k
      have : (∑ i : Fin n, J.lam i * (J.h3 i i k * w k)) =
          (∑ i : Fin n, J.lam i * J.h3 i i k) * w k := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, J.const_scalar_first k, zero_mul]
    simp_rw [hk, Finset.sum_const_zero]
  have hq_hw : (∑ i : Fin n, J.qMuVec μ i * hw i) = 0 := by
    dsimp only [hw]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hk : ∀ k : Fin n, (∑ i : Fin n, J.qMuVec μ i * (J.h3 i i k * w k)) = 0 := by
      intro k
      have : (∑ i : Fin n, J.qMuVec μ i * (J.h3 i i k * w k)) =
          (∑ i : Fin n, J.qMuVec μ i * J.h3 i i k) * w k := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hGrad k, zero_mul]
    simp_rw [hk, Finset.sum_const_zero]
  have hpsi_hw : (∑ i : Fin n, J.psiMuVec μ i * hw i) = 0 := by
    have hexp :
        (∑ i : Fin n, J.psiMuVec μ i * hw i) =
          (∑ i : Fin n, J.qMuVec μ i * hw i) -
            ((∑ j : Fin n, J.qMuVec μ j) / (n : ℝ)) * (∑ i : Fin n, hw i) -
            ((∑ j : Fin n, J.lam j * J.qMuVec μ j) / S) * (∑ i : Fin n, J.lam i * hw i) := by
      unfold psiMuVec
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hq_hw, hsum_hw, hlam_hw]; ring
  have hphi_hw :
      S * (∑ i : Fin n, J.phiStarMuVec μ i * hw i) = ∑ i : Fin n, J.aVec i * hw i := by
    unfold phiStarMuVec
    by_cases hpsi : J.psiMuSq μ = 0
    · simp only [hpsi, ↓reduceIte, phiVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by field_simp [hS0]
    · simp only [hpsi, ↓reduceIte]
      have hexp :
          (∑ i : Fin n, (J.phiVec i -
              ((∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) / J.psiMuSq μ) * J.psiMuVec μ i) * hw i) =
            (∑ i : Fin n, J.phiVec i * hw i) -
              ((∑ j : Fin n, J.phiVec j * J.psiMuVec μ j) / J.psiMuSq μ) *
                (∑ i : Fin n, J.psiMuVec μ i * hw i) := by
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hpsi_hw, mul_zero, sub_zero, Finset.mul_sum]
      unfold phiVec
      refine Finset.sum_congr rfl fun i _ => by field_simp [hS0]
  have ha_hw : (∑ i : Fin n, J.aVec i * hw i) = ∑ k : Fin n, w k * J.vecD k := by
    have hexp :
        (∑ i : Fin n, J.aVec i * hw i) =
          (∑ i : Fin n, (J.lam i) ^ 2 * hw i) -
            (J.f3 / S) * (∑ i : Fin n, J.lam i * hw i) -
            (S / (n : ℝ)) * (∑ i : Fin n, hw i) := by
      unfold aVec
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hlam_hw, hsum_hw]
    dsimp only [hw]
    unfold vecD
    simp only [mul_zero, sub_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  dsimp only [hw] at hphi_hw ha_hw
  linarith

/-- Cauchy–Schwarz consequence `(∑_k w_k D_k)² ≤ S² |φ_{*,μ}|² ∑_{i,j} B(w)_{ij}²`. -/
theorem sq_inner_vecD_le_matB {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (μ : ℝ)
    (hGrad : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0)
    (w : Fin n → ℝ) :
    (∑ k : Fin n, w k * J.vecD k) ^ 2 ≤
      S ^ 2 * J.phiStarMuSq μ * (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) := by
  rw [J.inner_vecD_eq_phiStarMu hn hS μ hGrad w, mul_pow]
  have hcs :=
    sq_sum_mul_le_sum_sq_mul_sum_sq Finset.univ (J.phiStarMuVec μ)
      (fun i : Fin n => ∑ k : Fin n, J.h3 i i k * w k)
  have hdiag_le :
      (∑ i : Fin n, (∑ k : Fin n, J.h3 i i k * w k) ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (f := fun j : Fin n => (J.matB w i j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hstep :
      (∑ i : Fin n, (J.phiStarMuVec μ i) ^ 2) *
          (∑ i : Fin n, (∑ k : Fin n, J.h3 i i k * w k) ^ 2) ≤
        (∑ i : Fin n, (J.phiStarMuVec μ i) ^ 2) *
          (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) :=
    mul_le_mul_of_nonneg_left hdiag_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcomb :
      (∑ i : Fin n, J.phiStarMuVec μ i * (∑ k : Fin n, J.h3 i i k * w k)) ^ 2 ≤
        J.phiStarMuSq μ * (∑ i : Fin n, ∑ j : Fin n, (J.matB w i j) ^ 2) := by
    unfold phiStarMuSq
    exact le_trans hcs hstep
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg S)
  linarith

/-- Componentwise bound `(2.19)`: `(D_l)² ≤ S² |φ_{*,μ}|² ∑_i h_{iil}²`. -/
theorem vecD_sq_le_diag {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (μ : ℝ)
    (hGrad : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0)
    (l : Fin n) :
    (J.vecD l) ^ 2 ≤ S ^ 2 * J.phiStarMuSq μ * (∑ i : Fin n, (J.h3 i i l) ^ 2) := by
  have hid := J.inner_vecD_eq_phiStarMu hn hS μ hGrad (fun k => kroneckerReal l k)
  have hlhs : (∑ k : Fin n, kroneckerReal l k * J.vecD k) = J.vecD l :=
    sum_kroneckerReal_mul l _
  have hrhs_in : ∀ i : Fin n, (∑ k : Fin n, J.h3 i i k * kroneckerReal l k) = J.h3 i i l := by
    intro i
    have : (∑ k : Fin n, J.h3 i i k * kroneckerReal l k) =
        ∑ k : Fin n, kroneckerReal l k * J.h3 i i k := by
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [this, sum_kroneckerReal_mul]
  rw [hlhs] at hid
  simp_rw [hrhs_in] at hid
  rw [hid, mul_pow]
  have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq Finset.univ (J.phiStarMuVec μ) (fun i => J.h3 i i l)
  have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg S)
  unfold phiStarMuSq
  linarith

/-- **Generalized Weighted `D_i²` Bound (`(2.17)` for arbitrary gradient multiplier `μ`)**:
`∑_i (((n + 2) / n) S + 2 λ_i²) D_i² ≤ (S - n) S⁴ |φ_{*,μ}|²`. -/
theorem weighted_vecD_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (μ : ℝ)
    (hGrad : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0) :
    (∑ i : Fin n, ((((n : ℝ) + 2) / (n : ℝ)) * S + 2 * (J.lam i) ^ 2) * (J.vecD i) ^ 2) ≤
      (S - (n : ℝ)) * S ^ 4 * J.phiStarMuSq μ := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS0 : S ≠ 0 := ne_of_gt hS
  -- Step 1: `h_{kkk}² ≤ (1 - 1 / n - λ_k² / S) ∑_j h_{jjk}²`
  have hdiag_cube : ∀ k : Fin n,
      (J.h3 k k k) ^ 2 ≤ (1 - 1 / (n : ℝ) - (J.lam k) ^ 2 / S) * (∑ j : Fin n, (J.h3 j j k) ^ 2) := by
    intro k
    let η : Fin n → ℝ := fun j => kroneckerReal k j - 1 / (n : ℝ) - (J.lam k * J.lam j) / S
    have hη_dot : (∑ j : Fin n, η j * J.h3 j j k) = J.h3 k k k := by
      have hexp :
          (∑ j : Fin n, η j * J.h3 j j k) =
            (∑ j : Fin n, kroneckerReal k j * J.h3 j j k) -
              (1 / (n : ℝ)) * (∑ j : Fin n, J.h3 j j k) -
              (J.lam k / S) * (∑ j : Fin n, J.lam j * J.h3 j j k) := by
        dsimp only [η]
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, sum_kroneckerReal_mul, J.minimal_covariant_first k, J.const_scalar_first k]
      ring
    have hη_sq : (∑ j : Fin n, (η j) ^ 2) = 1 - 1 / (n : ℝ) - (J.lam k) ^ 2 / S := by
      have hexp :
          (∑ j : Fin n, (η j) ^ 2) =
            (∑ j : Fin n, kroneckerReal k j) -
              (2 / (n : ℝ)) * (∑ j : Fin n, kroneckerReal k j) -
              (2 * J.lam k / S) * (∑ j : Fin n, kroneckerReal k j * J.lam j) +
              (∑ _ : Fin n, (1 / (n : ℝ)) ^ 2) +
              (2 * J.lam k / ((n : ℝ) * S)) * (∑ j : Fin n, J.lam j) +
              ((J.lam k) ^ 2 / S ^ 2) * (∑ j : Fin n, (J.lam j) ^ 2) := by
        dsimp only [η]
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold kroneckerReal
        split_ifs <;> ring
      have hkr1 : (∑ j : Fin n, kroneckerReal k j) = 1 := by
        simpa using sum_kroneckerReal_mul k (fun _ => (1 : ℝ))
      rw [hexp, hkr1, sum_kroneckerReal_mul, J.minimal_trace, J.norm_sq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn0, hS0]; ring
    have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq Finset.univ η (fun j => J.h3 j j k)
    rw [hη_dot, hη_sq] at hcs
    exact hcs
  -- Step 2: Combinatorial lower bound `∑_{i,j,k} h_{ijk}² ≥ ∑_k (3 ∑_j h_{jjk}² - 2 h_{kkk}²)`
  have hthree_count :
      (∑ k : Fin n, (3 * (∑ j : Fin n, (J.h3 j j k) ^ 2) - 2 * (J.h3 k k k) ^ 2)) ≤
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.h3 i j k) ^ 2 := by
    -- Pointwise on `(i, j, k)`: define weight `w(i, j, k)` taking value `1` on `(a, a, a)`,
    -- `1` on each of the 3 permutations of `(a, a, b)` (`a ≠ b`), and `0` when `i, j, k` are all distinct!
    let wInd : Fin n → Fin n → Fin n → ℝ := fun i j k =>
      if i = j ∨ i = k ∨ j = k then 1 else 0
    have hw_le :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, wInd i j k * (J.h3 i j k) ^ 2) ≤
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.h3 i j k) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      dsimp only [wInd]
      split_ifs <;> linarith [sq_nonneg (J.h3 i j k)]
    -- Inclusion-exclusion on `{i = j} ∪ {i = k} ∪ {j = k}`:
    -- `wInd i j k = δ_{ij} + δ_{ik} + δ_{jk} - (δ_{ij} δ_{ik} + δ_{ij} δ_{jk} + δ_{ik} δ_{jk}) + δ_{ij} δ_{jk}`
    -- Wait: check at all 3 partition types of `(i, j, k)`!
    --  1) `i = j = k`: `wInd = 1`, while `δ_{ij} + δ_{ik} + δ_{jk} - 2 δ_{ij} δ_{jk} = 3 - 2 = 1`!
    --  2) exactly two equal (e.g. `i = j ≠ k`): `wInd = 1`, while `δ_{ij} + δ_{ik} + δ_{jk} - 2 δ_{ij} δ_{jk} = 1 + 0 + 0 - 0 = 1`!
    --  3) all three distinct: `wInd = 0`, while `0 + 0 + 0 - 0 = 0`!!
    have hw_id : ∀ i j k : Fin n,
        wInd i j k =
          kroneckerReal i j + kroneckerReal i k + kroneckerReal j k -
            2 * (kroneckerReal i j * kroneckerReal j k) := by
      intro i j k
      dsimp only [wInd, kroneckerReal]
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = k
        · simp [hik]; norm_num
        · simp [hik]
      · by_cases hik : i = k
        · subst hik
          have hji : j ≠ i := fun h => hij h.symm
          simp [hij, hji]
        · by_cases hjk : j = k <;> simp [hij, hik, hjk]
    have hw_sum :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, wInd i j k * (J.h3 i j k) ^ 2) =
          ∑ k : Fin n, (3 * (∑ j : Fin n, (J.h3 j j k) ^ 2) - 2 * (J.h3 k k k) ^ 2) := by
      simp_rw [hw_id]
      have hs1 :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal i j * (J.h3 i j k) ^ 2) =
            ∑ k : Fin n, ∑ j : Fin n, (J.h3 j j k) ^ 2 := by
        have hr : ∀ i : Fin n,
            (∑ j : Fin n, ∑ k : Fin n, kroneckerReal i j * (J.h3 i j k) ^ 2) =
              ∑ k : Fin n, (J.h3 i i k) ^ 2 := by
          intro i
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => sum_kroneckerReal_mul i _
        simp_rw [hr]; rw [Finset.sum_comm]
      have hs2 :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal i k * (J.h3 i j k) ^ 2) =
            ∑ k : Fin n, ∑ j : Fin n, (J.h3 j j k) ^ 2 := by
        calc
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal i k * (J.h3 i j k) ^ 2)
              = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, kroneckerReal i k * (J.h3 i k j) ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
                  rw [J.h3_perm_ikj i j k]
          _ = ∑ k : Fin n, ∑ j : Fin n, (J.h3 j j k) ^ 2 := hs1
      have hs3 :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal j k * (J.h3 i j k) ^ 2) =
            ∑ k : Fin n, ∑ j : Fin n, (J.h3 j j k) ^ 2 := by
        calc
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal j k * (J.h3 i j k) ^ 2)
              = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, kroneckerReal j k * (J.h3 j k i) ^ 2 := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
                  rw [J.h3_perm_jki i j k]
          _ = ∑ k : Fin n, ∑ j : Fin n, (J.h3 j j k) ^ 2 := hs1
      have hs4 :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              (kroneckerReal i j * kroneckerReal j k) * (J.h3 i j k) ^ 2) =
            ∑ k : Fin n, (J.h3 k k k) ^ 2 := by
        have hr : ∀ i : Fin n,
            (∑ j : Fin n, ∑ k : Fin n,
                (kroneckerReal i j * kroneckerReal j k) * (J.h3 i j k) ^ 2) =
              (J.h3 i i i) ^ 2 := by
          intro i
          have hj : ∀ j : Fin n,
              (∑ k : Fin n, (kroneckerReal i j * kroneckerReal j k) * (J.h3 i j k) ^ 2) =
                kroneckerReal i j * (J.h3 i j j) ^ 2 := by
            intro j
            calc
              (∑ k : Fin n, (kroneckerReal i j * kroneckerReal j k) * (J.h3 i j k) ^ 2)
                  = ∑ k : Fin n, kroneckerReal j k * (kroneckerReal i j * (J.h3 i j k) ^ 2) := by
                      refine Finset.sum_congr rfl fun k _ => by ring
              _ = kroneckerReal i j * (J.h3 i j j) ^ 2 := sum_kroneckerReal_mul j _
          simp_rw [hj, sum_kroneckerReal_mul]
        simp_rw [hr]
      have hexp :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              (kroneckerReal i j + kroneckerReal i k + kroneckerReal j k -
                2 * (kroneckerReal i j * kroneckerReal j k)) * (J.h3 i j k) ^ 2) =
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal i j * (J.h3 i j k) ^ 2) +
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal i k * (J.h3 i j k) ^ 2) +
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kroneckerReal j k * (J.h3 i j k) ^ 2) -
              2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
                (kroneckerReal i j * kroneckerReal j k) * (J.h3 i j k) ^ 2) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      rw [hexp, hs1, hs2, hs3, hs4, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    linarith [hw_le, hw_sum]
  -- Step 3: Combine `hdiag_cube`, `hthree_count`, `sum_h3_sq_eq`, and `vecD_sq_le_diag`!
  have hsum_hjj :
      (∑ i : Fin n, ((((n : ℝ) + 2) / (n : ℝ)) * S + 2 * (J.lam i) ^ 2) *
          (∑ j : Fin n, (J.h3 j j i) ^ 2)) ≤
        (S - (n : ℝ)) * S ^ 2 := by
    have hpt : ∀ i : Fin n,
        ((((n : ℝ) + 2) / (n : ℝ)) + 2 * (J.lam i) ^ 2 / S) * (∑ j : Fin n, (J.h3 j j i) ^ 2) ≤
          3 * (∑ j : Fin n, (J.h3 j j i) ^ 2) - 2 * (J.h3 i i i) ^ 2 := by
      intro i
      have hc := hdiag_cube i
      have hid : 3 - 2 * (1 - 1 / (n : ℝ) - (J.lam i) ^ 2 / S) =
          (((n : ℝ) + 2) / (n : ℝ)) + 2 * (J.lam i) ^ 2 / S := by
        field_simp [hn0, hS0]; ring
      have hid_mul :
          ((((n : ℝ) + 2) / (n : ℝ)) + 2 * (J.lam i) ^ 2 / S) * (∑ j : Fin n, (J.h3 j j i) ^ 2) =
            (3 - 2 * (1 - 1 / (n : ℝ) - (J.lam i) ^ 2 / S)) * (∑ j : Fin n, (J.h3 j j i) ^ 2) := by
        rw [hid]
      linarith
    have hsum1 :
        (∑ i : Fin n, ((((n : ℝ) + 2) / (n : ℝ)) + 2 * (J.lam i) ^ 2 / S) *
            (∑ j : Fin n, (J.h3 j j i) ^ 2)) ≤
          S * (S - (n : ℝ)) := by
      calc
        (∑ i : Fin n, ((((n : ℝ) + 2) / (n : ℝ)) + 2 * (J.lam i) ^ 2 / S) *
            (∑ j : Fin n, (J.h3 j j i) ^ 2))
            ≤ ∑ i : Fin n, (3 * (∑ j : Fin n, (J.h3 j j i) ^ 2) - 2 * (J.h3 i i i) ^ 2) :=
              Finset.sum_le_sum fun i _ => hpt i
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.h3 i j k) ^ 2 := hthree_count
        _ = S * (S - (n : ℝ)) := sum_h3_sq_eq J
    have hmul := mul_le_mul_of_nonneg_left hsum1 (le_of_lt hS)
    have hlhs_s :
        S * (∑ i : Fin n, ((((n : ℝ) + 2) / (n : ℝ)) + 2 * (J.lam i) ^ 2 / S) *
            (∑ j : Fin n, (J.h3 j j i) ^ 2)) =
          ∑ i : Fin n, ((((n : ℝ) + 2) / (n : ℝ)) * S + 2 * (J.lam i) ^ 2) *
            (∑ j : Fin n, (J.h3 j j i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by field_simp [hn0, hS0]
    linarith
  calc
    (∑ i : Fin n, ((((n : ℝ) + 2) / (n : ℝ)) * S + 2 * (J.lam i) ^ 2) * (J.vecD i) ^ 2)
        ≤ ∑ i : Fin n, ((((n : ℝ) + 2) / (n : ℝ)) * S + 2 * (J.lam i) ^ 2) *
            (S ^ 2 * J.phiStarMuSq μ * (∑ j : Fin n, (J.h3 j j i) ^ 2)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hw_pos : 0 ≤ (((n : ℝ) + 2) / (n : ℝ)) * S + 2 * (J.lam i) ^ 2 :=
              add_nonneg (mul_nonneg (div_nonneg (by linarith) (le_of_lt hn_pos_r)) (le_of_lt hS))
                (mul_nonneg zero_le_two (sq_nonneg _))
            exact mul_le_mul_of_nonneg_left (J.vecD_sq_le_diag hn hS μ hGrad i) hw_pos
    _ = (S ^ 2 * J.phiStarMuSq μ) *
          (∑ i : Fin n, ((((n : ℝ) + 2) / (n : ℝ)) * S + 2 * (J.lam i) ^ 2) *
            (∑ j : Fin n, (J.h3 j j i) ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (S ^ 2 * J.phiStarMuSq μ) * ((S - (n : ℝ)) * S ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_hjj (mul_nonneg (sq_nonneg S) (J.phiStarMuSq_nonneg μ))
    _ = (S - (n : ℝ)) * S ^ 4 * J.phiStarMuSq μ := by ring

/-- **Generalized `(3.18)` Contraction Bound** (for arbitrary gradient multiplier `μ` and
`|φ_{*,μ}|² > 0`):
`∑_{i,j} (∑_k h_{ijk} λ_k D_k)² ≤ (n / (n + 2)) (S - n) S D - (2 n / (n + 2)) (D² / (S³ |φ_{*,μ}|²))`. -/
theorem gram_lam_vecD_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (μ : ℝ)
    (hGrad : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0)
    (hphi : 0 < J.phiStarMuSq μ) :
    (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) ≤
      ((n : ℝ) / ((n : ℝ) + 2)) * (S - (n : ℝ)) * S * J.termD -
        (2 * (n : ℝ) / ((n : ℝ) + 2)) * (J.termD ^ 2 / (S ^ 3 * J.phiStarMuSq μ)) := by
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := ne_of_gt hn2_pos
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hphi0 : J.phiStarMuSq μ ≠ 0 := ne_of_gt hphi
  -- Apply `gram_weighted_projection_bound` to `w_k = λ_k D_k` (`(3.15)`)
  have hgram := J.gram_weighted_projection_bound hn hS (fun k => J.lam k * J.vecD k)
  have hw_sq : (∑ k : Fin n, (J.lam k * J.vecD k) ^ 2) = J.termD := by
    unfold termD
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hw_sq] at hgram
  have hfn_lam2 :
      (fun k : Fin n => J.lam k * (J.lam k * J.vecD k)) =
        fun k : Fin n => (J.lam k) ^ 2 * J.vecD k := by
    funext k; ring
  rw [hfn_lam2] at hgram
  -- Apply `sq_inner_vecD_le_matB` to `w_k = λ_k² D_k` (`(3.17)`)
  have hD2 := J.sq_inner_vecD_le_matB hn hS μ hGrad (fun k => (J.lam k) ^ 2 * J.vecD k)
  have hD_lhs : (∑ k : Fin n, ((J.lam k) ^ 2 * J.vecD k) * J.vecD k) = J.termD := by
    unfold termD
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hD_lhs] at hD2
  have hmatB_lb :
      J.termD ^ 2 / (S ^ 2 * J.phiStarMuSq μ) ≤
        ∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => (J.lam k) ^ 2 * J.vecD k) i j) ^ 2 := by
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hS) hphi)]
    linarith
  have hstep :
      ((n : ℝ) + 2) * S *
          (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) +
        2 * (n : ℝ) * (J.termD ^ 2 / (S ^ 2 * J.phiStarMuSq μ)) ≤
      (n : ℝ) * (S - (n : ℝ)) * S ^ 2 * J.termD := by
    have hmul := mul_le_mul_of_nonneg_left hmatB_lb (by linarith : (0 : ℝ) ≤ 2 * (n : ℝ))
    linarith [hgram, hmul]
  have hdiv_pos : 0 < ((n : ℝ) + 2) * S := mul_pos hn2_pos hS
  rw [← sub_nonneg]
  have hrew :
      (((n : ℝ) / ((n : ℝ) + 2)) * (S - (n : ℝ)) * S * J.termD -
          (2 * (n : ℝ) / ((n : ℝ) + 2)) * (J.termD ^ 2 / (S ^ 3 * J.phiStarMuSq μ)) -
          (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2)) *
        (((n : ℝ) + 2) * S) =
      (n : ℝ) * (S - (n : ℝ)) * S ^ 2 * J.termD -
        (((n : ℝ) + 2) * S *
            (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) +
          2 * (n : ℝ) * (J.termD ^ 2 / (S ^ 2 * J.phiStarMuSq μ))) := by
    field_simp [hn2_ne, hS0, hphi0]; ring
  have hprod_nn :
      0 ≤ (((n : ℝ) / ((n : ℝ) + 2)) * (S - (n : ℝ)) * S * J.termD -
          (2 * (n : ℝ) / ((n : ℝ) + 2)) * (J.termD ^ 2 / (S ^ 3 * J.phiStarMuSq μ)) -
          (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2)) *
        (((n : ℝ) + 2) * S) := by
    rw [hrew]; linarith
  exact nonneg_of_mul_nonneg_left hprod_nn hdiv_pos

/-! ## Symmetrized Fourth-Order Hessian `u4` and Fourth-Order Contractions (`(3.1)–(3.6)`) -/

/-- Fully symmetrized fourth-order covariant derivative
`u_{ijkl} = (h_{ijkl} + h_{ijlk} + h_{iklj} + h_{jkli}) / 4`. -/
noncomputable def u4 {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k l : Fin n) : ℝ :=
  (J.h4 i j k l + J.h4 i j l k + J.h4 i k l j + J.h4 j k l i) / 4

theorem h4_perm_kji {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k l : Fin n) :
    J.h4 i j k l = J.h4 k j i l := by
  rw [J.h4_symm_codazzi i j k l, J.h4_symm_base i k j l, J.h4_symm_codazzi k i j l]

theorem h4_perm_jki {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k l : Fin n) :
    J.h4 i j k l = J.h4 j k i l := by
  rw [J.h4_symm_base i j k l, J.h4_symm_codazzi j i k l]

theorem h4_perm_kij {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k l : Fin n) :
    J.h4 i j k l = J.h4 k i j l := by
  rw [J.h4_symm_codazzi i j k l, J.h4_symm_base i k j l]

theorem u4_symm_ij {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k l : Fin n) :
    J.u4 i j k l = J.u4 j i k l := by
  unfold u4
  have h1 := J.h4_symm_base i j k l
  have h2 := J.h4_symm_base i j l k
  ring_nf
  linarith

theorem u4_symm_jk {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k l : Fin n) :
    J.u4 i j k l = J.u4 i k j l := by
  unfold u4
  have h1 := J.h4_symm_codazzi i j k l
  have h2 := J.h4_perm_jki i j l k
  have h3 := J.h4_perm_kji i k l j
  have h4 := J.h4_symm_base j k l i
  linarith

theorem u4_symm_kl {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k l : Fin n) :
    J.u4 i j k l = J.u4 i j l k := by
  unfold u4
  have h1 := J.h4_symm_codazzi i k l j
  have h2 := J.h4_symm_codazzi j k l i
  linarith

theorem u4_symm_il {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k l : Fin n) :
    J.u4 i j k l = J.u4 l j k i := by
  rw [J.u4_symm_ij i j k l, J.u4_symm_jk j i k l, J.u4_symm_kl j k i l,
    J.u4_symm_jk j k l i, J.u4_symm_ij j l k i]

theorem u4_symm_jl {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k l : Fin n) :
    J.u4 i j k l = J.u4 i l k j := by
  rw [J.u4_symm_jk i j k l, J.u4_symm_kl i k j l, J.u4_symm_jk i k l j]

/-- **Pythagorean Symmetrized Fourth-Order Norm Identity (`(3.1)`)**:
`∑_{i,j,k,l} u_{ijkl}² = 3 (A - 2 B) - (3 / 2) S f + (((2 + 3 / (2 n)) t - (1 + 3 / n)) t S³)`
for `0 < n` and `0 < S`, where `t = (S - n) / S`. -/
theorem sum_u4_sq_eq {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) :
    let t : ℝ := (S - (n : ℝ)) / S
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.u4 i j k l) ^ 2) =
      3 * (J.termA - 2 * J.termB) - (3 / 2) * S * J.fDev +
        (((2 + 3 / (2 * (n : ℝ))) * t - (1 + 3 / (n : ℝ))) * t * S ^ 3) := by
  intro t
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hS0 : S ≠ 0 := ne_of_gt hS
  -- 1. Orthogonal projection: `∑ h4 * u4 = ∑ u4²`, hence `∑ h4² - ∑ u4² = ∑ (h4 - u4)²`
  have hhu :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i j k l * J.u4 i j k l) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.u4 i j k l) ^ 2 := by
    have hp1 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i j l k * J.u4 i j k l) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i j k l * J.u4 i j k l := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      rw [J.u4_symm_kl i j l k]
    have hp2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i k l j * J.u4 i j k l) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i j k l * J.u4 i j k l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i k l j * J.u4 i j k l)
            = ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n, J.h4 i k l j * J.u4 i k l j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
                rw [J.u4_symm_jk i j k l, J.u4_symm_kl i k j l]
        _ = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i j k l * J.u4 i j k l := rfl
    have hp3 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 j k l i * J.u4 i j k l) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i j k l * J.u4 i j k l := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 j k l i * J.u4 i j k l)
            = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, J.h4 j k l i * J.u4 j k l i := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
                rw [J.u4_symm_ij i j k l, J.u4_symm_jk j i k l, J.u4_symm_kl j k i l]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i j k l * J.u4 i j k l := rfl
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.u4 i j k l) ^ 2) =
          (1 / 4) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i j k l * J.u4 i j k l) +
            (1 / 4) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i j l k * J.u4 i j k l) +
            (1 / 4) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i k l j * J.u4 i j k l) +
            (1 / 4) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 j k l i * J.u4 i j k l) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have hu_def :
          J.u4 i j k l =
            (J.h4 i j k l + J.h4 i j l k + J.h4 i k l j + J.h4 j k l i) / 4 := rfl
      calc
        (J.u4 i j k l) ^ 2
            = ((J.h4 i j k l + J.h4 i j l k + J.h4 i k l j + J.h4 j k l i) / 4) * J.u4 i j k l := by
              rw [sq, ← hu_def]
        _ = 1 / 4 * (J.h4 i j k l * J.u4 i j k l) + 1 / 4 * (J.h4 i j l k * J.u4 i j k l) +
              1 / 4 * (J.h4 i k l j * J.u4 i j k l) + 1 / 4 * (J.h4 j k l i * J.u4 i j k l) := by
              ring
    rw [hexp, hp1, hp2, hp3]; ring
  have hpyth :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.h4 i j k l) ^ 2) -
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.u4 i j k l) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.h4 i j k l - J.u4 i j k l) ^ 2 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.h4 i j k l - J.u4 i j k l) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.h4 i j k l) ^ 2) -
            2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.h4 i j k l * J.u4 i j k l) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.u4 i j k l) ^ 2) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hhu]; ring
  -- 2. Express `h4 - u4` via the Ricci commutator `R4 a b c e = κ a b * (δ_{ac} δ_{be} - δ_{ae} δ_{bc})`
  let κ : Fin n → Fin n → ℝ := fun a b => (J.lam a - J.lam b) * (1 + J.lam a * J.lam b)
  let R4 : Fin n → Fin n → Fin n → Fin n → ℝ := fun a b c e =>
    κ a b * (kroneckerReal a c * kroneckerReal b e - kroneckerReal a e * kroneckerReal b c)
  have hκ_anti : ∀ a b : Fin n, κ b a = -κ a b := by intro a b; dsimp only [κ]; ring
  have hκ_diag : ∀ a : Fin n, κ a a = 0 := by intro a; dsimp only [κ]; ring
  have hdiff_R4 : ∀ i j k l : Fin n,
      J.h4 i j k l - J.u4 i j k l = (1 / 4) * (R4 i j k l + R4 i k j l + R4 k j i l) := by
    intro i j k l
    have hr1 : J.h4 i j k l - J.h4 i j l k = R4 i j k l := by
      rw [J.ricci_comm i j k l]; dsimp only [R4, κ]; ring
    have hr2 : J.h4 i j k l - J.h4 i k l j = R4 i k j l := by
      rw [J.h4_symm_codazzi i j k l, J.ricci_comm i k j l]; dsimp only [R4, κ]; ring
    have hr3 : J.h4 i j k l - J.h4 j k l i = R4 k j i l := by
      rw [J.h4_perm_kji i j k l, J.h4_symm_base j k l i, J.ricci_comm k j i l]
      dsimp only [R4, κ]; ring
    unfold u4
    linarith
  -- Compute `∑ (R4 i j k l)² = 2 ∑_{a,b} (κ a b)²` and `∑ R4 i j k l * R4 i k j l = ∑_{a,b} (κ a b)²`
  have hR4_sq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (R4 i j k l) ^ 2) =
        2 * ∑ a : Fin n, ∑ b : Fin n, (κ a b) ^ 2 := by
    have hk1 : ∀ a : Fin n, (∑ k : Fin n, kroneckerReal a k) = 1 := fun a => by
      simpa using sum_kroneckerReal_mul a (fun _ => (1 : ℝ))
    have hkl : ∀ i j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n, (R4 i j k l) ^ 2) = 2 * (κ i j) ^ 2 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp [R4, hκ_diag]
      · have hpt : ∀ k l : Fin n,
            (R4 i j k l) ^ 2 =
              (κ i j) ^ 2 * (kroneckerReal i k * kroneckerReal j l) +
                (κ i j) ^ 2 * (kroneckerReal i l * kroneckerReal j k) := by
          intro k l
          dsimp only [R4, kroneckerReal]
          by_cases hik : i = k
          · subst hik
            by_cases hjl : j = l
            · subst hjl
              have hji : j ≠ i := fun h => hij h.symm
              simp [hij, hji]
            · simp [hjl]
          · by_cases hil : i = l
            · subst hil
              by_cases hjk : j = k
              · subst hjk
                have hji : j ≠ i := fun h => hij h.symm
                simp [hij, hji]
              · simp [hik, hjk]
            · simp [hik, hil]
        simp_rw [hpt, Finset.sum_add_distrib]
        have hs1 :
            (∑ k : Fin n, ∑ l : Fin n,
                (κ i j) ^ 2 * (kroneckerReal i k * kroneckerReal j l)) = (κ i j) ^ 2 := by
          calc
            (∑ k : Fin n, ∑ l : Fin n,
                (κ i j) ^ 2 * (kroneckerReal i k * kroneckerReal j l))
                = (κ i j) ^ 2 * (∑ k : Fin n, kroneckerReal i k * (∑ l : Fin n, kroneckerReal j l)) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    simp_rw [← mul_assoc]
                    rw [← Finset.mul_sum]
            _ = (κ i j) ^ 2 := by rw [hk1 j]; simp only [mul_one]; rw [hk1 i]; ring
        have hs2 :
            (∑ k : Fin n, ∑ l : Fin n,
                (κ i j) ^ 2 * (kroneckerReal i l * kroneckerReal j k)) = (κ i j) ^ 2 := by
          rw [Finset.sum_comm]
          calc
            (∑ l : Fin n, ∑ k : Fin n,
                (κ i j) ^ 2 * (kroneckerReal i l * kroneckerReal j k))
                = (κ i j) ^ 2 * (∑ l : Fin n, kroneckerReal i l * (∑ k : Fin n, kroneckerReal j k)) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun l _ => ?_
                    simp_rw [← mul_assoc]
                    rw [← Finset.mul_sum]
            _ = (κ i j) ^ 2 := by rw [hk1 j]; simp only [mul_one]; rw [hk1 i]; ring
        rw [hs1, hs2]; ring
    simp_rw [hkl, ← Finset.mul_sum]
  have hR4_cross :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, R4 i j k l * R4 i k j l) =
        ∑ a : Fin n, ∑ b : Fin n, (κ a b) ^ 2 := by
    have hinner : ∀ i j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n, R4 i j k l * R4 i k j l) = (κ i j) ^ 2 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp [R4, hκ_diag]
      · have hpt : ∀ k l : Fin n,
            R4 i j k l * R4 i k j l =
              kroneckerReal j k * (kroneckerReal i l * (κ i j) ^ 2) := by
          intro k l
          by_cases hjk : j = k
          · subst hjk
            by_cases hil : i = l
            · subst hil
              have hji : j ≠ i := fun h => hij h.symm
              dsimp only [R4, kroneckerReal]
              simp [hij, hji]; ring
            · dsimp only [R4, kroneckerReal]
              simp [hij, hil]
          · have hkj : k ≠ j := fun h => hjk h.symm
            by_cases hik : i = k
            · subst hik
              dsimp only [R4, kroneckerReal]
              simp [hjk, hκ_diag]
            · dsimp only [R4, kroneckerReal]
              simp [hij, hjk, hkj, hik]
        simp_rw [hpt, ← Finset.mul_sum, sum_kroneckerReal_mul]
    simp_rw [hinner]
  -- Symmetry shows all 3 squared terms equal `2 ∑ κ²` and all 3 cross pairs equal `∑ κ²`!
  have hsq2 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (R4 i k j l) ^ 2) =
        2 * ∑ a : Fin n, ∑ b : Fin n, (κ a b) ^ 2 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (R4 i k j l) ^ 2)
          = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, (R4 i k j l) ^ 2 :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = 2 * ∑ a : Fin n, ∑ b : Fin n, (κ a b) ^ 2 := hR4_sq
  have hswap13 : ∀ (g : Fin n → Fin n → Fin n → ℝ),
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, g i j k) =
        ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n, g i j k := by
    intro g
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, g i j k)
          = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, g i j k := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, g i j k :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n, g i j k := Finset.sum_comm
  have hsq3 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (R4 k j i l) ^ 2) =
        2 * ∑ a : Fin n, ∑ b : Fin n, (κ a b) ^ 2 := by
    rw [hswap13 (fun i j k => ∑ l : Fin n, (R4 k j i l) ^ 2)]
    exact hR4_sq
  have hR4_sym12 : ∀ a b c e : Fin n, R4 b a c e = R4 a b c e := by
    intro a b c e
    dsimp only [R4]
    rw [hκ_anti a b]
    ring
  have hcr13 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, R4 i j k l * R4 k j i l) =
        ∑ a : Fin n, ∑ b : Fin n, (κ a b) ^ 2 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, R4 i j k l * R4 k j i l)
          = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, R4 j i k l * R4 j k i l := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [hR4_sym12 i j k l, hR4_sym12 k j i l]
      _ = ∑ a : Fin n, ∑ b : Fin n, (κ a b) ^ 2 := hR4_cross
  have hcr23 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, R4 i k j l * R4 k j i l) =
        ∑ a : Fin n, ∑ b : Fin n, (κ a b) ^ 2 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, R4 i k j l * R4 k j i l)
          = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n, ∑ l : Fin n, R4 k i j l * R4 k j i l := by
              rw [hswap13 (fun i j k => ∑ l : Fin n, R4 i k j l * R4 k j i l)]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
              rw [hR4_sym12 i k j l]
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, R4 k i j l * R4 k j i l :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, (κ a b) ^ 2 := hR4_cross
  have hdiff_sum :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.h4 i j k l - J.u4 i j k l) ^ 2) =
        (3 / 4) * ∑ a : Fin n, ∑ b : Fin n, (κ a b) ^ 2 := by
    simp_rw [hdiff_R4]
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((1 / 4) * (R4 i j k l + R4 i k j l + R4 k j i l)) ^ 2) =
          (1 / 16) *
            ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (R4 i j k l) ^ 2) +
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (R4 i k j l) ^ 2) +
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (R4 k j i l) ^ 2) +
              2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, R4 i j k l * R4 i k j l) +
              2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, R4 i j k l * R4 k j i l) +
              2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, R4 i k j l * R4 k j i l)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hR4_sq, hsq2, hsq3, hR4_cross, hcr13, hcr23]; ring
  -- 3. Evaluate `∑_{a,b} (κ a b)² = 2 (S f₄ - f₃² - 2 S² + n S)`
  have hkap_eval :
      (∑ a : Fin n, ∑ b : Fin n, (κ a b) ^ 2) =
        2 * (S * J.f4 - J.f3 ^ 2 - 2 * S ^ 2 + (n : ℝ) * S) := by
    have hprod : ∀ (p q : Fin n → ℝ),
        (∑ a : Fin n, ∑ b : Fin n, p a * q b) = (∑ a : Fin n, p a) * (∑ b : Fin n, q b) := by
      intro p q
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    have hexp :
        (∑ a : Fin n, ∑ b : Fin n, (κ a b) ^ 2) =
          (∑ a : Fin n, ∑ b : Fin n, (J.lam a) ^ 2 * (1 : ℝ)) +
            (∑ a : Fin n, ∑ b : Fin n, (1 : ℝ) * (J.lam b) ^ 2) -
            2 * (∑ a : Fin n, ∑ b : Fin n, J.lam a * J.lam b) +
            2 * (∑ a : Fin n, ∑ b : Fin n, (J.lam a) ^ 3 * J.lam b) +
            2 * (∑ a : Fin n, ∑ b : Fin n, J.lam a * (J.lam b) ^ 3) -
            4 * (∑ a : Fin n, ∑ b : Fin n, (J.lam a) ^ 2 * (J.lam b) ^ 2) +
            (∑ a : Fin n, ∑ b : Fin n, (J.lam a) ^ 4 * (J.lam b) ^ 2) +
            (∑ a : Fin n, ∑ b : Fin n, (J.lam a) ^ 2 * (J.lam b) ^ 4) -
            2 * (∑ a : Fin n, ∑ b : Fin n, (J.lam a) ^ 3 * (J.lam b) ^ 3) := by
      dsimp only [κ]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hexp, hprod, hprod, hprod, hprod, hprod, hprod, hprod, hprod, hprod,
      J.norm_sq, J.minimal_trace]
    unfold f3 f4
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  -- 4. Combine with `J.peng_terng_fourth_norm` and `J.fDev_eq`!
  have hpt := J.peng_terng_fourth_norm
  unfold termA termB
  have hf_eq := J.fDev_eq hn hS
  rw [hkap_eval] at hdiff_sum
  have h4_val :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.h4 i j k l) ^ 2) =
        ((((2 * (n : ℝ) + 3) * (S - (n : ℝ)) - ((n : ℝ) + 3) * S) * (S - (n : ℝ)) * S) / (n : ℝ)) +
          3 * (J.termA - 2 * J.termB) := by
    unfold termA termB
    have hdiv :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.h4 i j k l) ^ 2) =
          ((n : ℝ) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.h4 i j k l) ^ 2)) /
            (n : ℝ) := by
      field_simp [hn0]
    rw [hdiv, hpt]
    field_simp [hn0]
  unfold termA termB at h4_val
  rw [h4_val, hdiff_sum] at hpyth
  have halg :
      ((((2 * (n : ℝ) + 3) * (S - (n : ℝ)) - ((n : ℝ) + 3) * S) * (S - (n : ℝ)) * S) / (n : ℝ)) -
          (3 / 4) * (2 * (S * J.f4 - J.f3 ^ 2 - 2 * S ^ 2 + (n : ℝ) * S)) =
        -(3 / 2) * S * (J.f4 - J.f3 ^ 2 / S - S ^ 2 / (n : ℝ)) +
          (((2 + 3 / (2 * (n : ℝ))) * ((S - (n : ℝ)) / S) - (1 + 3 / (n : ℝ))) *
            ((S - (n : ℝ)) / S) * S ^ 3) := by
    field_simp [hn0, hS0]; ring
  dsimp only [t]
  rw [hf_eq]
  linarith [hpyth, halg]

/-! ### Partial Traces `(3.2)` of `u4` -/

/-- First trace identity in `(3.2)`: `∑_i u_{iikl} = -((S - n) / 2) λ_k δ_{kl}`. -/
theorem sum_u4_diag {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (k l : Fin n) :
    (∑ i : Fin n, J.u4 i i k l) = -((S - (n : ℝ)) / 2) * (J.lam k * kroneckerReal k l) := by
  have h1 : (∑ i : Fin n, J.h4 i i k l) = 0 := J.minimal_covariant_second k l
  have h2 : (∑ i : Fin n, J.h4 i i l k) = 0 := J.minimal_covariant_second l k
  have h3 : (∑ i : Fin n, J.h4 i k l i) = ((n : ℝ) - S) * (J.lam k * kroneckerReal k l) := by
    have hc : (∑ i : Fin n, J.h4 i k l i) = ∑ i : Fin n, J.h4 k l i i := by
      refine Finset.sum_congr rfl fun i _ => by rw [J.h4_perm_jki i k l i]
    rw [hc, J.simons_laplacian k l]
  have hexp :
      (∑ i : Fin n, J.u4 i i k l) =
        (1 / 4) * ((∑ i : Fin n, J.h4 i i k l) + (∑ i : Fin n, J.h4 i i l k) +
          2 * (∑ i : Fin n, J.h4 i k l i)) := by
    unfold u4
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, h1, h2, h3]; ring

/-- Second trace identity in `(3.2)`:
`∑_i λ_i u_{iikl} = -G_{kl} + (1 / 2) (a_k + (S - n) / n) S δ_{kl}` for `0 < n`, `0 < S`. -/
theorem sum_lam_u4_diag {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) (k l : Fin n) :
    (∑ i : Fin n, J.lam i * J.u4 i i k l) =
      -J.gramG k l + (1 / 2) * (J.aVec k + (S - (n : ℝ)) / (n : ℝ)) * S * kroneckerReal k l := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hS0 : S ≠ 0 := ne_of_gt hS
  have h1 : (∑ i : Fin n, J.lam i * J.h4 i i k l) = -J.gramG k l := J.const_scalar_second k l
  have h2 : (∑ i : Fin n, J.lam i * J.h4 i i l k) = -J.gramG k l := by
    rw [J.const_scalar_second l k]
    unfold gramG
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_comm]
  -- Evaluate `∑_i λ_i h_{ikli} = ∑_i λ_i h_{klii} - ∑_i λ_i (h_{klii} - h_{ikil})`?
  -- Wait: `h_{ikli} = h_{kili}` (`h4_symm_base`), and by `ricci_comm k l i i`? NO!
  -- `h_{ikil} = h_{iikl}` (`h4_symm_codazzi`), so `h_{ikli} - h_{iikl} = h_{ikil} - h_{ikli}` negated:
  -- `h_{ikli} = h_{iikl} - (h_{ikil} - h_{ikli}) = h_{iikl} - (λ_i - λ_k)(δ_{ii} δ_{kl} - δ_{il} δ_{ki})(1 + λ_i λ_k)`!
  have h3 :
      (∑ i : Fin n, J.lam i * J.h4 i k l i) =
        -J.gramG k l + ((J.aVec k + (S - (n : ℝ)) / (n : ℝ)) * S) * kroneckerReal k l := by
    have hpt : ∀ i : Fin n,
        J.h4 i k l i = J.h4 i i k l -
          (J.lam i - J.lam k) * (kroneckerReal i i * kroneckerReal k l -
            kroneckerReal i l * kroneckerReal k i) * (1 + J.lam i * J.lam k) := by
      intro i
      have hrc := J.ricci_comm i k i l
      have hsc := J.h4_symm_codazzi i i k l
      linarith
    simp_rw [hpt]
    have hexp :
        (∑ i : Fin n, J.lam i * (J.h4 i i k l -
            (J.lam i - J.lam k) * (kroneckerReal i i * kroneckerReal k l -
              kroneckerReal i l * kroneckerReal k i) * (1 + J.lam i * J.lam k))) =
          (∑ i : Fin n, J.lam i * J.h4 i i k l) -
            kroneckerReal k l * (∑ i : Fin n, J.lam i * (J.lam i - J.lam k) * (1 + J.lam i * J.lam k)) +
            (∑ i : Fin n, kroneckerReal k i * (kroneckerReal i l *
              (J.lam i * (J.lam i - J.lam k) * (1 + J.lam i * J.lam k)))) := by
      simp only [kroneckerReal_self, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, h1, sum_kroneckerReal_mul k]
    have hzero_k :
        kroneckerReal k l * (J.lam k * (J.lam k - J.lam k) * (1 + J.lam k * J.lam k)) = 0 := by
      ring
    rw [hzero_k, add_zero]
    have hpoly :
        (∑ i : Fin n, J.lam i * (J.lam i - J.lam k) * (1 + J.lam i * J.lam k)) =
          (∑ i : Fin n, (J.lam i) ^ 2) - J.lam k * (∑ i : Fin n, J.lam i) +
            J.lam k * J.f3 - (J.lam k) ^ 2 * (∑ i : Fin n, (J.lam i) ^ 2) := by
      unfold f3
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpoly, J.norm_sq, J.minimal_trace]
    unfold aVec
    field_simp [hn0, hS0]; ring
  have hexp :
      (∑ i : Fin n, J.lam i * J.u4 i i k l) =
        (1 / 4) * ((∑ i : Fin n, J.lam i * J.h4 i i k l) +
          (∑ i : Fin n, J.lam i * J.h4 i i l k) +
          2 * (∑ i : Fin n, J.lam i * J.h4 i k l i)) := by
    unfold u4
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, h1, h2, h3]; ring

/-- Third trace identity in `(3.2)`: `∑_{i,j,k} h_{ijk} u_{ijkl} = -(3 / 2) λ_l D_l`. -/
theorem sum_h3_u4 {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (l : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.u4 i j k l) =
      -(3 / 2) * J.lam l * J.vecD l := by
  -- Use `peng_terng_grad_orth l` (`∑ h_{ijk} h_{ijkl} = 0`) and `ricci_comm`!
  have h0 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.h4 i j k l) = 0 :=
    J.peng_terng_grad_orth l
  have hrc_sum :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.h4 i j l k) =
        -2 * J.lam l * J.vecD l := by
    have hpt : ∀ i j k : Fin n,
        J.h3 i j k * J.h4 i j l k =
          J.h3 i j k * J.h4 i j k l -
            J.h3 i j k * ((J.lam i - J.lam j) *
              (kroneckerReal i k * kroneckerReal j l - kroneckerReal i l * kroneckerReal j k) *
              (1 + J.lam i * J.lam j)) := by
      intro i j k
      have hr := J.ricci_comm i j k l
      linarith [congrArg (fun x => J.h3 i j k * x) hr]
    simp_rw [hpt, Finset.sum_sub_distrib, h0, zero_sub]
    -- Evaluate `∑_{i,j,k} h_{ijk} (λ_i - λ_j) (δ_{ik} δ_{jl} - δ_{il} δ_{jk}) (1 + λ_i λ_j)`
    have ht1 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            J.h3 i j k * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j) *
              (kroneckerReal i k * kroneckerReal j l)) =
          J.lam l * J.vecD l := by
      have hi : ∀ i : Fin n,
          (∑ j : Fin n, ∑ k : Fin n,
              J.h3 i j k * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j) *
                (kroneckerReal i k * kroneckerReal j l)) =
            J.h3 i l i * (J.lam i - J.lam l) * (1 + J.lam i * J.lam l) := by
        intro i
        have hj : ∀ j : Fin n,
            (∑ k : Fin n, J.h3 i j k * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j) *
                (kroneckerReal i k * kroneckerReal j l)) =
              kroneckerReal j l * (J.h3 i j i * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j)) := by
          intro j
          calc
            (∑ k : Fin n, J.h3 i j k * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j) *
                (kroneckerReal i k * kroneckerReal j l))
                = ∑ k : Fin n, kroneckerReal i k *
                    (kroneckerReal j l * (J.h3 i j k * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j))) := by
                    refine Finset.sum_congr rfl fun k _ => by ring
            _ = kroneckerReal j l * (J.h3 i j i * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j)) :=
                  sum_kroneckerReal_mul i _
        simp_rw [hj]
        have hjl :
            (∑ j : Fin n, kroneckerReal j l * (J.h3 i j i * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j))) =
              ∑ j : Fin n, (J.h3 i j i * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j)) * kroneckerReal j l := by
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hjl, sum_mul_kroneckerReal]
      simp_rw [hi]
      have hili : ∀ i : Fin n, J.h3 i l i = J.h3 i i l := fun i => J.h3_perm_ikj i l i
      simp_rw [hili]
      have hexp :
          (∑ i : Fin n, J.h3 i i l * (J.lam i - J.lam l) * (1 + J.lam i * J.lam l)) =
            (∑ i : Fin n, J.lam i * J.h3 i i l) -
              J.lam l * (∑ i : Fin n, J.h3 i i l) +
              J.lam l * (∑ i : Fin n, (J.lam i) ^ 2 * J.h3 i i l) -
              (J.lam l) ^ 2 * (∑ i : Fin n, J.lam i * J.h3 i i l) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, J.const_scalar_first l, J.minimal_covariant_first l]
      unfold vecD; ring
    have ht2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            J.h3 i j k * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j) *
              (kroneckerReal i l * kroneckerReal j k)) =
          -(J.lam l * J.vecD l) := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            J.h3 i j k * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j) *
              (kroneckerReal i l * kroneckerReal j k))
            = -(∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
                J.h3 j i k * (J.lam j - J.lam i) * (1 + J.lam j * J.lam i) *
                  (kroneckerReal j k * kroneckerReal i l)) := by
                rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [J.h3_perm_jik i j k]; ring
        _ = -(J.lam l * J.vecD l) := congrArg Neg.neg ht1
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            J.h3 i j k * ((J.lam i - J.lam j) *
              (kroneckerReal i k * kroneckerReal j l - kroneckerReal i l * kroneckerReal j k) *
              (1 + J.lam i * J.lam j))) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              J.h3 i j k * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j) *
                (kroneckerReal i k * kroneckerReal j l)) -
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              J.h3 i j k * (J.lam i - J.lam j) * (1 + J.lam i * J.lam j) *
                (kroneckerReal i l * kroneckerReal j k)) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, ht1, ht2]; ring
  -- By symmetry of `h3` in `(i, j, k)`, the 3rd and 4th terms in `u4` give the same `-2 λ_l D_l`!
  have hrc_3 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.h4 i k l j) =
        -2 * J.lam l * J.vecD l := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.h4 i k l j)
          = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, J.h3 i k j * J.h4 i k l j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
              rw [J.h3_perm_ikj i j k]
      _ = -2 * J.lam l * J.vecD l := hrc_sum
  have hrc_4 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.h4 j k l i) =
        -2 * J.lam l * J.vecD l := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.h4 j k l i)
          = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, J.h3 j k i * J.h4 j k l i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
              rw [J.h3_perm_jki i j k]
      _ = -2 * J.lam l * J.vecD l := hrc_sum
  have hexp :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.u4 i j k l) =
        (1 / 4) * ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.h4 i j k l) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.h4 i j l k) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.h4 i k l j) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.h4 j k l i)) := by
    unfold u4
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [hexp, h0, hrc_sum, hrc_3, hrc_4]; ring

/-! ### Fourth-Order Basis Tensors `(3.3)`, Lemma 3.1, and Generalized Theorem 3.2 -/

/-- Basis 4-tensor `X_{ijkl} = h_{ij} a_{kl} + a_{ij} h_{kl}`. -/
noncomputable def tensorX {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (i j k l : Fin n) : ℝ :=
  (J.lam i * kroneckerReal i j) * (J.aVec k * kroneckerReal k l) +
    (J.aVec i * kroneckerReal i j) * (J.lam k * kroneckerReal k l)

/-- Basis 4-tensor `Y_{ijkl} = (S / 3) (h_{ij} δ_{kl} + h_{kl} δ_{ij} + h_{ik} δ_{jl} + h_{il} δ_{jk} + h_{kj} δ_{il} + h_{jl} δ_{ik})`. -/
noncomputable def tensorY {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (i j k l : Fin n) : ℝ :=
  (S / 3) *
    (J.lam i * kroneckerReal i j * kroneckerReal k l +
      J.lam k * kroneckerReal k l * kroneckerReal i j +
      J.lam i * kroneckerReal i k * kroneckerReal j l +
      J.lam i * kroneckerReal i l * kroneckerReal j k +
      J.lam k * kroneckerReal k j * kroneckerReal i l +
      J.lam j * kroneckerReal j l * kroneckerReal i k)

/-- Basis 4-tensor `Z_{ijkl} = h_{ij} h_{kl}`. -/
def tensorZ {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (i j k l : Fin n) : ℝ :=
  (J.lam i * kroneckerReal i j) * (J.lam k * kroneckerReal k l)

/-- Basis 4-tensor `V_{ijkl}(b) = b_i h_{jkl} + b_j h_{kli} + b_k h_{lij} + b_l h_{ijk}`. -/
def tensorV {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) (b : Fin n → ℝ)
    (i j k l : Fin n) : ℝ :=
  b i * J.h3 j k l + b j * J.h3 k l i + b k * J.h3 l i j + b l * J.h3 i j k

/-- Universal cyclic shift identity on `(Fin n)⁴` against any totally symmetric 4-tensor `T`. -/
private theorem sum4_cyclic_mul_symm {n : ℕ}
    (T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ i j k l, T i j k l = T j i k l)
    (h23 : ∀ i j k l, T i j k l = T i k j l)
    (h34 : ∀ i j k l, T i j k l = T i j l k)
    (g : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (g i j k l + g j k l i + g k l i j + g l i j k) * T i j k l) =
      4 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g i j k l * T i j k l := by
  have hcyc : ∀ (f : Fin n → Fin n → Fin n → Fin n → ℝ),
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f j k l i * T i j k l) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f i j k l * T i j k l := by
    intro f
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f j k l i * T i j k l)
          = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, f j k l i * T j k l i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
              rw [h12 i j k l, h23 j i k l, h34 j k i l]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f i j k l * T i j k l := rfl
  have hc1 := hcyc g
  have hc2 := (hcyc (fun i j k l => g j k l i)).trans hc1
  have hc3 := (hcyc (fun i j k l => g k l i j)).trans hc2
  have hexp :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (g i j k l + g j k l i + g k l i j + g l i j k) * T i j k l) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g i j k l * T i j k l) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g j k l i * T i j k l) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g k l i j * T i j k l) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g l i j k * T i j k l) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hexp, hc1, hc2, hc3]; ring

/-- Total symmetry of `tensorY` under adjacent index swaps.
(Exported together with the fourth-order contraction and completed-square lemmas below for
downstream reuse in `HarmonicFourthOrderAndCayleyHamilton.lean`.) -/
theorem tensorY_symm_all {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) :
    (∀ i j k l : Fin n, J.tensorY i j k l = J.tensorY j i k l) ∧
    (∀ i j k l : Fin n, J.tensorY i j k l = J.tensorY i k j l) ∧
    (∀ i j k l : Fin n, J.tensorY i j k l = J.tensorY i j l k) := by
  have hlk : ∀ a b : Fin n, J.lam a * kroneckerReal a b = J.lam b * kroneckerReal b a := by
    intro a b; unfold kroneckerReal
    by_cases h : a = b
    · subst h; rfl
    · have h' : b ≠ a := fun hba => h hba.symm; simp [h, h']
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l; unfold tensorY
    rw [hlk i j, kroneckerReal_comm i j, hlk i k, hlk k j]; ring
  · intro i j k l; unfold tensorY
    rw [hlk k j, kroneckerReal_comm k j]; ring
  · intro i j k l; unfold tensorY
    rw [hlk k l, kroneckerReal_comm k l, hlk k j, hlk j l]; ring

/-- Pairing of any totally symmetric 4-tensor `T` against `tensorY`. -/
theorem sum4_mul_tensorY {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ i j k l, T i j k l = T j i k l)
    (h23 : ∀ i j k l, T i j k l = T i k j l)
    (h34 : ∀ i j k l, T i j k l = T i j l k) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * J.tensorY i j k l) =
      2 * S * (∑ i : Fin n, J.lam i * (∑ k : Fin n, T i i k k)) := by
  have hbase :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          T i j k l * (J.lam i * kroneckerReal i j * kroneckerReal k l)) =
        ∑ i : Fin n, J.lam i * (∑ k : Fin n, T i i k k) := by
    have hij : ∀ i : Fin n,
        (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            T i j k l * (J.lam i * kroneckerReal i j * kroneckerReal k l)) =
          J.lam i * (∑ k : Fin n, T i i k k) := by
      intro i
      have hj : ∀ j : Fin n,
          (∑ k : Fin n, ∑ l : Fin n,
              T i j k l * (J.lam i * kroneckerReal i j * kroneckerReal k l)) =
            kroneckerReal i j * (J.lam i * (∑ k : Fin n, T i j k k)) := by
        intro j
        have hk : ∀ k : Fin n,
            (∑ l : Fin n, T i j k l * (J.lam i * kroneckerReal i j * kroneckerReal k l)) =
              kroneckerReal i j * (J.lam i * T i j k k) := by
          intro k
          calc
            (∑ l : Fin n, T i j k l * (J.lam i * kroneckerReal i j * kroneckerReal k l))
                = ∑ l : Fin n, kroneckerReal k l * (kroneckerReal i j * (J.lam i * T i j k l)) := by
                    refine Finset.sum_congr rfl fun l _ => by ring
            _ = kroneckerReal i j * (J.lam i * T i j k k) := sum_kroneckerReal_mul k _
        simp_rw [hk, ← Finset.mul_sum]
      simp_rw [hj, sum_kroneckerReal_mul]
    simp_rw [hij]
  have ht2 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          T i j k l * (J.lam k * kroneckerReal k l * kroneckerReal i j)) =
        ∑ i : Fin n, J.lam i * (∑ k : Fin n, T i i k k) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          T i j k l * (J.lam k * kroneckerReal k l * kroneckerReal i j))
          = ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              T k l i j * (J.lam k * kroneckerReal k l * kroneckerReal i j) := by
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => ?_
              have hsym : T i j k l = T k l i j := by
                rw [h23 i j k l, h12 i k j l, h34 k i j l, h23 k i l j]
              rw [hsym]
      _ = ∑ i : Fin n, J.lam i * (∑ k : Fin n, T i i k k) := hbase
  have ht3 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          T i j k l * (J.lam i * kroneckerReal i k * kroneckerReal j l)) =
        ∑ i : Fin n, J.lam i * (∑ k : Fin n, T i i k k) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          T i j k l * (J.lam i * kroneckerReal i k * kroneckerReal j l))
          = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              T i k j l * (J.lam i * kroneckerReal i k * kroneckerReal j l) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun l _ => by rw [h23 i j k l]
      _ = ∑ i : Fin n, J.lam i * (∑ k : Fin n, T i i k k) := hbase
  have ht4 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          T i j k l * (J.lam i * kroneckerReal i l * kroneckerReal j k)) =
        ∑ i : Fin n, J.lam i * (∑ k : Fin n, T i i k k) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          T i j k l * (J.lam i * kroneckerReal i l * kroneckerReal j k))
          = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
              T i j l k * (J.lam i * kroneckerReal i l * kroneckerReal j k) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by
                rw [h34 i j k l]
      _ = ∑ i : Fin n, J.lam i * (∑ k : Fin n, T i i k k) := ht3
  have ht5 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          T i j k l * (J.lam k * kroneckerReal k j * kroneckerReal i l)) =
        ∑ i : Fin n, J.lam i * (∑ k : Fin n, T i i k k) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          T i j k l * (J.lam k * kroneckerReal k j * kroneckerReal i l))
          = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              T i j k l * (J.lam k * kroneckerReal k j * kroneckerReal i l) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
            T k i j l * (J.lam k * kroneckerReal k j * kroneckerReal i l) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
              rw [h23 i j k l, h12 i k j l]
      _ = ∑ i : Fin n, J.lam i * (∑ k : Fin n, T i i k k) := ht3
  have ht6 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          T i j k l * (J.lam j * kroneckerReal j l * kroneckerReal i k)) =
        ∑ i : Fin n, J.lam i * (∑ k : Fin n, T i i k k) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          T i j k l * (J.lam j * kroneckerReal j l * kroneckerReal i k))
          = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              T j i k l * (J.lam j * kroneckerReal j l * kroneckerReal i k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [h12 i j k l]
      _ = ∑ i : Fin n, J.lam i * (∑ k : Fin n, T i i k k) := ht4
  have hexp :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * J.tensorY i j k l) =
        (S / 3) *
          ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              T i j k l * (J.lam i * kroneckerReal i j * kroneckerReal k l)) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              T i j k l * (J.lam k * kroneckerReal k l * kroneckerReal i j)) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              T i j k l * (J.lam i * kroneckerReal i k * kroneckerReal j l)) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              T i j k l * (J.lam i * kroneckerReal i l * kroneckerReal j k)) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              T i j k l * (J.lam k * kroneckerReal k j * kroneckerReal i l)) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              T i j k l * (J.lam j * kroneckerReal j l * kroneckerReal i k))) := by
    unfold tensorY
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hexp, hbase, ht2, ht3, ht4, ht5, ht6]; ring

/-- Contractions among `X`, `Y`, `Z`, and `⟨u4, Y⟩`. -/
theorem fourth_order_contractions_XZY {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) :
    let t : ℝ := (S - (n : ℝ)) / S
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorZ i j k l) ^ 2) = S ^ 2) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorX i j k l) ^ 2) = 2 * S * J.fDev) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorZ i j k l) = 0) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorY i j k l) ^ 2) =
      (2 * ((n : ℝ) + 4) / 3) * S ^ 3) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorY i j k l) =
      -t * S ^ 3) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorY i j k l) =
      (8 / 3) * S * J.fDev) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorZ i j k l * J.tensorY i j k l) =
      (4 / 3) * S * J.f3) := by
  intro t
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hkr2 : ∀ p q : Fin n, kroneckerReal p q * kroneckerReal p q = kroneckerReal p q := by
    intro p q; unfold kroneckerReal; split_ifs <;> norm_num
  have h4_split :
      ∀ (f1 f2 : Fin n → Fin n → ℝ),
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f1 i j * f2 k l) =
          (∑ i : Fin n, ∑ j : Fin n, f1 i j) * (∑ k : Fin n, ∑ l : Fin n, f2 k l) := by
    intro f1 f2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  have h2_diag_prod :
      ∀ (p q : Fin n → ℝ),
        (∑ i : Fin n, ∑ j : Fin n, (p i * kroneckerReal i j) * (q i * kroneckerReal i j)) =
          ∑ i : Fin n, p i * q i := by
    intro p q
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      (∑ j : Fin n, (p i * kroneckerReal i j) * (q i * kroneckerReal i j))
          = ∑ j : Fin n, kroneckerReal i j * (p i * q i) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have : (p i * kroneckerReal i j) * (q i * kroneckerReal i j) =
                  (kroneckerReal i j * kroneckerReal i j) * (p i * q i) := by ring
              rw [this, hkr2 i j]
      _ = p i * q i := sum_kroneckerReal_mul i _
  rcases J.tensorY_symm_all with ⟨hY_sym_ij, hY_sym_jk, hY_sym_kl⟩
  have hZZ : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorZ i j k l) ^ 2) = S ^ 2 := by
    have hrw :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorZ i j k l) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((J.lam i * kroneckerReal i j) * (J.lam i * kroneckerReal i j)) *
              ((J.lam k * kroneckerReal k l) * (J.lam k * kroneckerReal k l)) := by
      unfold tensorZ
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hrw]; simp_rw [h4_split, h2_diag_prod, ← sq]; rw [J.norm_sq]
  have hXX : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorX i j k l) ^ 2) = 2 * S * J.fDev := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorX i j k l) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((J.lam i * kroneckerReal i j) * (J.lam i * kroneckerReal i j)) *
                ((J.aVec k * kroneckerReal k l) * (J.aVec k * kroneckerReal k l))) +
            2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((J.lam i * kroneckerReal i j) * (J.aVec i * kroneckerReal i j)) *
                ((J.aVec k * kroneckerReal k l) * (J.lam k * kroneckerReal k l))) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((J.aVec i * kroneckerReal i j) * (J.aVec i * kroneckerReal i j)) *
                ((J.lam k * kroneckerReal k l) * (J.lam k * kroneckerReal k l))) := by
      unfold tensorX
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp]; simp_rw [h4_split, h2_diag_prod, ← sq]
    rw [J.norm_sq, J.sum_lam_mul_aVec_eq_zero hS]
    unfold fDev; ring
  have hXZ : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorZ i j k l) = 0 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorZ i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((J.lam i * kroneckerReal i j) * (J.lam i * kroneckerReal i j)) *
                ((J.lam k * kroneckerReal k l) * (J.aVec k * kroneckerReal k l))) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((J.lam i * kroneckerReal i j) * (J.aVec i * kroneckerReal i j)) *
                ((J.lam k * kroneckerReal k l) * (J.lam k * kroneckerReal k l))) := by
      unfold tensorX tensorZ
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp]; simp_rw [h4_split, h2_diag_prod]
    rw [J.sum_lam_mul_aVec_eq_zero hS]; ring
  have hYY :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorY i j k l) ^ 2) =
        (2 * ((n : ℝ) + 4) / 3) * S ^ 3 := by
    simp_rw [sq]
    rw [J.sum4_mul_tensorY J.tensorY hY_sym_ij hY_sym_jk hY_sym_kl]
    have hY_diag : ∀ i : Fin n, (∑ k : Fin n, J.tensorY i i k k) = ((S * ((n : ℝ) + 4)) / 3) * J.lam i := by
      intro i
      unfold tensorY
      have hexp :
          (∑ k : Fin n, (S / 3) *
              (J.lam i * kroneckerReal i i * kroneckerReal k k +
                J.lam k * kroneckerReal k k * kroneckerReal i i +
                J.lam i * kroneckerReal i k * kroneckerReal i k +
                J.lam i * kroneckerReal i k * kroneckerReal i k +
                J.lam k * kroneckerReal k i * kroneckerReal i k +
                J.lam i * kroneckerReal i k * kroneckerReal i k)) =
            (S / 3) * ((∑ _ : Fin n, J.lam i) + (∑ k : Fin n, J.lam k) +
              3 * J.lam i * (∑ k : Fin n, kroneckerReal i k) +
              (∑ k : Fin n, kroneckerReal i k * J.lam k)) := by
        simp only [kroneckerReal_self, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hki := kroneckerReal_comm k i
        have hk2 := hkr2 i k
        rw [hki]
        linear_combination (S / 3) * 3 * J.lam i * hk2 + (S / 3) * J.lam k * hk2
      have hk1 : (∑ k : Fin n, kroneckerReal i k) = 1 := by
        simpa using sum_kroneckerReal_mul i (fun _ => (1 : ℝ))
      rw [hexp, J.minimal_trace, hk1, sum_kroneckerReal_mul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hY_diag]
    have hexp2 :
        (∑ i : Fin n, J.lam i * (S * ((n : ℝ) + 4) / 3 * J.lam i)) =
          (S * ((n : ℝ) + 4) / 3) * (∑ i : Fin n, (J.lam i) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp2, J.norm_sq]; ring
  have huY :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorY i j k l) =
        -t * S ^ 3 := by
    rw [J.sum4_mul_tensorY J.u4 J.u4_symm_ij J.u4_symm_jk J.u4_symm_kl]
    have hdiag : ∀ i : Fin n, (∑ k : Fin n, J.u4 i i k k) = -((S - (n : ℝ)) / 2) * J.lam i := by
      intro i
      calc
        (∑ k : Fin n, J.u4 i i k k) = ∑ k : Fin n, J.u4 k k i i := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [J.u4_symm_jk i i k k, J.u4_symm_ij i k i k, J.u4_symm_kl k i i k, J.u4_symm_jk k i k i]
        _ = -((S - (n : ℝ)) / 2) * J.lam i := by
              simpa [kroneckerReal_self] using J.sum_u4_diag i i
    simp_rw [hdiag]
    have hexp :
        (∑ i : Fin n, J.lam i * (-((S - (n : ℝ)) / 2) * J.lam i)) =
          -((S - (n : ℝ)) / 2) * (∑ i : Fin n, (J.lam i) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, J.norm_sq]; dsimp only [t]; field_simp [hS0]
  have hpair_prod_Y :
      ∀ (p q : Fin n → ℝ) (_ : ∑ i : Fin n, p i = 0) (_ : ∑ i : Fin n, q i = 0),
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.tensorY i j k l) =
          (4 / 3) * S * (∑ i : Fin n, J.lam i * p i * q i) := by
    intro p q hp0 hq0
    have hstep1 : ∀ i : Fin n,
        (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.tensorY i j k l) =
          p i * (∑ k : Fin n, q k * J.tensorY i i k k) := by
      intro i
      have hj : ∀ j : Fin n,
          (∑ k : Fin n, ∑ l : Fin n,
              ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.tensorY i j k l) =
            kroneckerReal i j * (p i * (∑ k : Fin n, q k * J.tensorY i j k k)) := by
        intro j
        have hk : ∀ k : Fin n,
            (∑ l : Fin n,
                ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.tensorY i j k l) =
              kroneckerReal i j * (p i * (q k * J.tensorY i j k k)) := by
          intro k
          calc
            (∑ l : Fin n,
                ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.tensorY i j k l)
                = ∑ l : Fin n, kroneckerReal k l *
                    (kroneckerReal i j * (p i * (q k * J.tensorY i j k l))) := by
                    refine Finset.sum_congr rfl fun l _ => by ring
            _ = kroneckerReal i j * (p i * (q k * J.tensorY i j k k)) := sum_kroneckerReal_mul k _
        simp_rw [hk, ← Finset.mul_sum]
      simp_rw [hj, sum_kroneckerReal_mul]
    simp_rw [hstep1]
    have hstep2 : ∀ i : Fin n,
        (∑ k : Fin n, q k * J.tensorY i i k k) =
          (S / 3) * ((∑ k : Fin n, J.lam k * q k) + 4 * J.lam i * q i) := by
      intro i
      unfold tensorY
      have hexp :
          (∑ k : Fin n, q k * ((S / 3) *
              (J.lam i * kroneckerReal i i * kroneckerReal k k +
                J.lam k * kroneckerReal k k * kroneckerReal i i +
                J.lam i * kroneckerReal i k * kroneckerReal i k +
                J.lam i * kroneckerReal i k * kroneckerReal i k +
                J.lam k * kroneckerReal k i * kroneckerReal i k +
                J.lam i * kroneckerReal i k * kroneckerReal i k))) =
            (S / 3) * (J.lam i * (∑ k : Fin n, q k) + (∑ k : Fin n, J.lam k * q k) +
              3 * J.lam i * (∑ k : Fin n, kroneckerReal i k * q k) +
              (∑ k : Fin n, kroneckerReal i k * (J.lam k * q k))) := by
        simp only [kroneckerReal_self, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hki := kroneckerReal_comm k i
        have hk2 := hkr2 i k
        rw [hki]
        linear_combination (S / 3) * 3 * J.lam i * q k * hk2 + (S / 3) * J.lam k * q k * hk2
      rw [hexp, hq0, sum_kroneckerReal_mul, sum_kroneckerReal_mul]; ring
    simp_rw [hstep2]
    set Lq : ℝ := ∑ k : Fin n, J.lam k * q k
    have hexp2 :
        (∑ i : Fin n, p i * ((S / 3) * (Lq + 4 * J.lam i * q i))) =
          ((S / 3) * Lq) * (∑ i : Fin n, p i) +
            (4 / 3) * S * (∑ i : Fin n, J.lam i * p i * q i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp2, hp0]; ring
  have hXY :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorY i j k l) =
        (8 / 3) * S * J.fDev := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorY i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((J.lam i * kroneckerReal i j) * (J.aVec k * kroneckerReal k l)) * J.tensorY i j k l) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((J.aVec i * kroneckerReal i j) * (J.lam k * kroneckerReal k l)) * J.tensorY i j k l) := by
      unfold tensorX
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp,
      hpair_prod_Y J.lam J.aVec J.minimal_trace (J.sum_aVec_eq_zero hn),
      hpair_prod_Y J.aVec J.lam (J.sum_aVec_eq_zero hn) J.minimal_trace]
    have hlam2a : (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) = J.fDev := by
      have hs :
          (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i) =
            J.fDev + (J.f3 / S) * (∑ i : Fin n, J.lam i * J.aVec i) +
              (S / (n : ℝ)) * (∑ i : Fin n, J.aVec i) := by
        unfold fDev aVec
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hs, J.sum_lam_mul_aVec_eq_zero hS, J.sum_aVec_eq_zero hn]; ring
    have hc1 : (∑ i : Fin n, J.lam i * J.lam i * J.aVec i) = J.fDev := by
      rw [← hlam2a]; refine Finset.sum_congr rfl fun i _ => by ring
    have hc2 : (∑ i : Fin n, J.lam i * J.aVec i * J.lam i) = J.fDev := by
      rw [← hlam2a]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hc1, hc2]; ring
  have hZY :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorZ i j k l * J.tensorY i j k l) =
        (4 / 3) * S * J.f3 := by
    unfold tensorZ
    rw [hpair_prod_Y J.lam J.lam J.minimal_trace J.minimal_trace]
    unfold f3
    refine congrArg ((4 / 3) * S * ·) (Finset.sum_congr rfl fun i _ => by ring)
  exact ⟨hZZ, hXX, hXZ, hYY, huY, hXY, hZY⟩

/-- Contractions `⟨u4, Z⟩ = -C` and `⟨X, u4⟩ = -2 A + S f + 2 f₃ C / S + 2 t S³ / n`. -/
theorem fourth_order_contractions_u4_XZ {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hS : 0 < S) :
    let t : ℝ := (S - (n : ℝ)) / S
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorZ i j k l) =
      -J.termC) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.u4 i j k l) =
      -2 * J.termA + S * J.fDev + 2 * J.f3 * J.termC / S + 2 * t * S ^ 3 / (n : ℝ)) := by
  intro t
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hpair_prod_u4 :
      ∀ (p q : Fin n → ℝ),
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.u4 i j k l) =
          ∑ i : Fin n, ∑ k : Fin n, p i * q k * J.u4 i i k k := by
    intro p q
    refine Finset.sum_congr rfl fun i _ => ?_
    have hj : ∀ j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
            ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.u4 i j k l) =
          kroneckerReal i j * (∑ k : Fin n, p i * q k * J.u4 i j k k) := by
      intro j
      have hk : ∀ k : Fin n,
          (∑ l : Fin n, ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.u4 i j k l) =
            kroneckerReal i j * (p i * q k * J.u4 i j k k) := by
        intro k
        calc
          (∑ l : Fin n, ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.u4 i j k l)
              = ∑ l : Fin n, kroneckerReal k l * (kroneckerReal i j * (p i * q k * J.u4 i j k l)) := by
                  refine Finset.sum_congr rfl fun l _ => by ring
          _ = kroneckerReal i j * (p i * q k * J.u4 i j k k) := sum_kroneckerReal_mul k _
      simp_rw [hk, ← Finset.mul_sum]
    simp_rw [hj, sum_kroneckerReal_mul]
  have hG_C : (∑ k : Fin n, J.lam k * J.gramG k k) = J.termC := by
    unfold gramG termC
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [J.h3_perm_kij j k i]; ring
  have hG_A : (∑ k : Fin n, (J.lam k) ^ 2 * J.gramG k k) = J.termA := by
    unfold gramG termA
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [J.h3_perm_kij j k i]; ring
  have huZ :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorZ i j k l) =
        -J.termC := by
    have hcomm :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorZ i j k l) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((J.lam i * kroneckerReal i j) * (J.lam k * kroneckerReal k l)) * J.u4 i j k l := by
      unfold tensorZ
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hcomm, hpair_prod_u4, Finset.sum_comm]
    have hk : ∀ k : Fin n,
        (∑ i : Fin n, J.lam i * J.lam k * J.u4 i i k k) =
          J.lam k * (-J.gramG k k + (1 / 2) * (J.aVec k + (S - (n : ℝ)) / (n : ℝ)) * S) := by
      intro k
      calc
        (∑ i : Fin n, J.lam i * J.lam k * J.u4 i i k k)
            = J.lam k * (∑ i : Fin n, J.lam i * J.u4 i i k k) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = J.lam k * (-J.gramG k k + (1 / 2) * (J.aVec k + (S - (n : ℝ)) / (n : ℝ)) * S) := by
              rw [J.sum_lam_u4_diag hn hS k k, kroneckerReal_self]; ring
    simp_rw [hk]
    have hexp :
        (∑ k : Fin n, J.lam k * (-J.gramG k k + (1 / 2) * (J.aVec k + (S - (n : ℝ)) / (n : ℝ)) * S)) =
          -(∑ k : Fin n, J.lam k * J.gramG k k) +
            (S / 2) * (∑ k : Fin n, J.lam k * J.aVec k) +
            ((S - (n : ℝ)) * S / (2 * (n : ℝ))) * (∑ k : Fin n, J.lam k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, hG_C, J.sum_lam_mul_aVec_eq_zero hS, J.minimal_trace]; ring
  have hXu :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.u4 i j k l) =
        -2 * J.termA + S * J.fDev + 2 * J.f3 * J.termC / S + 2 * t * S ^ 3 / (n : ℝ) := by
    have hhalf :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((J.lam i * kroneckerReal i j) * (J.aVec k * kroneckerReal k l)) * J.u4 i j k l) =
          -J.termA + (1 / 2) * S * J.fDev + J.f3 * J.termC / S + t * S ^ 3 / (n : ℝ) := by
      rw [hpair_prod_u4, Finset.sum_comm]
      have hk : ∀ k : Fin n,
          (∑ i : Fin n, J.lam i * J.aVec k * J.u4 i i k k) =
            J.aVec k * (-J.gramG k k + (1 / 2) * (J.aVec k + (S - (n : ℝ)) / (n : ℝ)) * S) := by
        intro k
        calc
          (∑ i : Fin n, J.lam i * J.aVec k * J.u4 i i k k)
              = J.aVec k * (∑ i : Fin n, J.lam i * J.u4 i i k k) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = J.aVec k * (-J.gramG k k + (1 / 2) * (J.aVec k + (S - (n : ℝ)) / (n : ℝ)) * S) := by
                rw [J.sum_lam_u4_diag hn hS k k, kroneckerReal_self]; ring
      simp_rw [hk]
      have hG_1 : (∑ k : Fin n, J.gramG k k) = S * (S - (n : ℝ)) := by
        unfold gramG
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans (sum_h3_sq_eq J)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [← sq]
      have haG :
          (∑ k : Fin n, J.aVec k * J.gramG k k) =
            J.termA - (J.f3 / S) * J.termC - (S / (n : ℝ)) * (S * (S - (n : ℝ))) := by
        rw [← hG_A, ← hG_C, ← hG_1]
        unfold aVec
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hexp :
          (∑ k : Fin n, J.aVec k * (-J.gramG k k + (1 / 2) * (J.aVec k + (S - (n : ℝ)) / (n : ℝ)) * S)) =
            -(∑ k : Fin n, J.aVec k * J.gramG k k) +
              (S / 2) * J.fDev +
              ((S - (n : ℝ)) * S / (2 * (n : ℝ))) * (∑ k : Fin n, J.aVec k) := by
        unfold fDev
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hexp, haG, J.sum_aVec_eq_zero hn]
      dsimp only [t]; field_simp [hn0, hS0]; ring
    have hhalf2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((J.aVec i * kroneckerReal i j) * (J.lam k * kroneckerReal k l)) * J.u4 i j k l) =
          -J.termA + (1 / 2) * S * J.fDev + J.f3 * J.termC / S + t * S ^ 3 / (n : ℝ) := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((J.aVec i * kroneckerReal i j) * (J.lam k * kroneckerReal k l)) * J.u4 i j k l)
            = ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
                ((J.lam k * kroneckerReal k l) * (J.aVec i * kroneckerReal i j)) * J.u4 k l i j := by
                rw [Finset.sum_comm]
                refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => ?_
                have hsym : J.u4 i j k l = J.u4 k l i j := by
                  rw [J.u4_symm_jk i j k l, J.u4_symm_ij i k j l,
                    J.u4_symm_kl k i j l, J.u4_symm_jk k i l j]
                rw [hsym]; ring
        _ = -J.termA + (1 / 2) * S * J.fDev + J.f3 * J.termC / S + t * S ^ 3 / (n : ℝ) := hhalf
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.u4 i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((J.lam i * kroneckerReal i j) * (J.aVec k * kroneckerReal k l)) * J.u4 i j k l) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((J.aVec i * kroneckerReal i j) * (J.lam k * kroneckerReal k l)) * J.u4 i j k l) := by
      unfold tensorX
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hhalf, hhalf2]; ring
  exact ⟨huZ, hXu⟩

/-- All five fourth-order contractions involving `tensorV J b` for `b_l = λ_l D_l / S²`. -/
theorem fourth_order_contractions_V {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hS : 0 < S) :
    let t : ℝ := (S - (n : ℝ)) / S
    let b : Fin n → ℝ := fun l => J.lam l * J.vecD l / S ^ 2
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorY i j k l) = 0) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorZ i j k l) = 0) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorV b i j k l) =
      4 * J.termD / S ^ 2) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorV b i j k l) =
      -6 * J.termD / S ^ 2) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorV b i j k l) ^ 2) =
      4 * t * J.termD / S ^ 2 +
        (12 / S ^ 4) * (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2)) := by
  intro t b
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hb_dot : (∑ l : Fin n, b l * J.lam l * J.vecD l) = J.termD / S ^ 2 := by
    dsimp only [b]; unfold termD; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hb_sq : (∑ l : Fin n, (b l) ^ 2) = J.termD / S ^ 4 := by
    dsimp only [b]; unfold termD; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hV_eq_cyc : ∀ i j k l : Fin n,
      J.tensorV b i j k l =
        (b l * J.h3 i j k) + (b i * J.h3 j k l) + (b j * J.h3 k l i) + (b k * J.h3 l i j) := by
    intro i j k l; unfold tensorV; ring
  have hV_sym_ij : ∀ i j k l : Fin n, J.tensorV b i j k l = J.tensorV b j i k l := by
    intro i j k l; unfold tensorV
    rw [J.h3_perm_jki j k l, J.h3_perm_kij k l i, J.h3_perm_ikj l i j, J.h3_perm_jik i j k]; ring
  have hV_sym_jk : ∀ i j k l : Fin n, J.tensorV b i j k l = J.tensorV b i k j l := by
    intro i j k l; unfold tensorV
    rw [J.h3_perm_jik j k l, J.h3_perm_jki k l i, J.h3_perm_kij l i j, J.h3_perm_ikj i j k]; ring
  have hV_sym_kl : ∀ i j k l : Fin n, J.tensorV b i j k l = J.tensorV b i j l k := by
    intro i j k l; unfold tensorV
    rw [J.h3_perm_ikj j k l, J.h3_perm_jik k l i, J.h3_perm_jki l i j, J.h3_perm_kij i j k]; ring
  have hVY :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorY i j k l) = 0 := by
    rw [J.sum4_mul_tensorY (J.tensorV b) hV_sym_ij hV_sym_jk hV_sym_kl]
    have hV_diag : ∀ i : Fin n, (∑ k : Fin n, J.tensorV b i i k k) = 2 * ∑ k : Fin n, b k * J.h3 i i k := by
      intro i; unfold tensorV
      have hexp :
          (∑ k : Fin n, (b i * J.h3 i k k + b i * J.h3 k k i + b k * J.h3 k i i + b k * J.h3 i i k)) =
            2 * b i * (∑ k : Fin n, J.h3 k k i) + 2 * (∑ k : Fin n, b k * J.h3 i i k) := by
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [J.h3_perm_jki i k k, J.h3_perm_jki k i i]; ring
      rw [hexp, J.minimal_covariant_first i]; ring
    simp_rw [hV_diag]
    have hswap :
        (∑ i : Fin n, J.lam i * (2 * ∑ k : Fin n, b k * J.h3 i i k)) =
          2 * ∑ k : Fin n, b k * (∑ i : Fin n, J.lam i * J.h3 i i k) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hswap]
    simp_rw [J.const_scalar_first, mul_zero, Finset.sum_const_zero, mul_zero]
  have hpair_prod_V :
      ∀ (p q : Fin n → ℝ),
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.tensorV b i j k l) =
          2 * (∑ k : Fin n, b k * q k * (∑ i : Fin n, p i * J.h3 i i k)) +
            2 * (∑ i : Fin n, b i * p i * (∑ k : Fin n, q k * J.h3 k k i)) := by
    intro p q
    have h1 : ∀ i : Fin n,
        (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.tensorV b i j k l) =
          ∑ k : Fin n, p i * q k * J.tensorV b i i k k := by
      intro i
      have hj : ∀ j : Fin n,
          (∑ k : Fin n, ∑ l : Fin n,
              ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.tensorV b i j k l) =
            kroneckerReal i j * (∑ k : Fin n, p i * q k * J.tensorV b i j k k) := by
        intro j
        have hk : ∀ k : Fin n,
            (∑ l : Fin n, ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.tensorV b i j k l) =
              kroneckerReal i j * (p i * q k * J.tensorV b i j k k) := by
          intro k
          calc
            (∑ l : Fin n, ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)) * J.tensorV b i j k l)
                = ∑ l : Fin n, kroneckerReal k l * (kroneckerReal i j * (p i * q k * J.tensorV b i j k l)) := by
                    refine Finset.sum_congr rfl fun l _ => by ring
            _ = kroneckerReal i j * (p i * q k * J.tensorV b i j k k) := sum_kroneckerReal_mul k _
        simp_rw [hk, ← Finset.mul_sum]
      simp_rw [hj, sum_kroneckerReal_mul]
    simp_rw [h1]
    have hdiagV : ∀ i k : Fin n,
        J.tensorV b i i k k = 2 * b i * J.h3 k k i + 2 * b k * J.h3 i i k := by
      intro i k; unfold tensorV; rw [J.h3_perm_jki i k k, J.h3_perm_jki k i i]; ring
    simp_rw [hdiagV]
    have hexp :
        (∑ i : Fin n, ∑ k : Fin n, p i * q k * (2 * b i * J.h3 k k i + 2 * b k * J.h3 i i k)) =
          (∑ i : Fin n, ∑ k : Fin n, 2 * ((b k * q k) * (p i * J.h3 i i k))) +
            (∑ i : Fin n, 2 * ((b i * p i) * (∑ k : Fin n, q k * J.h3 k k i))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hexp]
    have hcomm1 :
        (∑ i : Fin n, ∑ k : Fin n, 2 * ((b k * q k) * (p i * J.h3 i i k))) =
          2 * (∑ k : Fin n, b k * q k * (∑ i : Fin n, p i * J.h3 i i k)) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
    have hcomm2 :
        (∑ i : Fin n, 2 * ((b i * p i) * (∑ k : Fin n, q k * J.h3 k k i))) =
          2 * (∑ i : Fin n, b i * p i * (∑ k : Fin n, q k * J.h3 k k i)) := by
      simp_rw [← Finset.mul_sum]
    rw [hcomm1, hcomm2]
  have hVZ :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorZ i j k l) = 0 := by
    have hc :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorZ i j k l) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((J.lam i * kroneckerReal i j) * (J.lam k * kroneckerReal k l)) * J.tensorV b i j k l := by
      unfold tensorZ
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hc, hpair_prod_V]
    simp_rw [J.const_scalar_first, mul_zero, Finset.sum_const_zero]; ring
  have ha_h3 : ∀ k : Fin n, (∑ i : Fin n, J.aVec i * J.h3 i i k) = J.vecD k := by
    intro k
    have hexp :
        (∑ i : Fin n, J.aVec i * J.h3 i i k) =
          J.vecD k - (J.f3 / S) * (∑ i : Fin n, J.lam i * J.h3 i i k) -
            (S / (n : ℝ)) * (∑ i : Fin n, J.h3 i i k) := by
      unfold aVec vecD
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, J.const_scalar_first k, J.minimal_covariant_first k]; ring
  have hXV :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorV b i j k l) =
        4 * J.termD / S ^ 2 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorV b i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((J.lam i * kroneckerReal i j) * (J.aVec k * kroneckerReal k l)) * J.tensorV b i j k l) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              ((J.aVec i * kroneckerReal i j) * (J.lam k * kroneckerReal k l)) * J.tensorV b i j k l) := by
      unfold tensorX
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hpair_prod_V, hpair_prod_V]
    simp_rw [J.const_scalar_first, ha_h3, mul_zero, Finset.sum_const_zero]
    rw [hb_dot]; ring
  have huV :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorV b i j k l) =
        -6 * J.termD / S ^ 2 := by
    have hc :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorV b i j k l) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.u4 i j k l := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hc]
    simp_rw [hV_eq_cyc]
    rw [sum4_cyclic_mul_symm J.u4 J.u4_symm_ij J.u4_symm_jk J.u4_symm_kl (fun i j k l => b l * J.h3 i j k)]
    have hinner :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (b l * J.h3 i j k) * J.u4 i j k l) =
          -(3 / 2) * (∑ l : Fin n, b l * J.lam l * J.vecD l) := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (b l * J.h3 i j k) * J.u4 i j k l)
            = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n, (b l * J.h3 i j k) * J.u4 i j k l :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n, ∑ k : Fin n, (b l * J.h3 i j k) * J.u4 i j k l :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ l : Fin n, b l * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, J.h3 i j k * J.u4 i j k l) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => by ring
        _ = -(3 / 2) * (∑ l : Fin n, b l * J.lam l * J.vecD l) := by
              simp_rw [J.sum_h3_u4, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
    rw [hinner, hb_dot]; ring
  have hVV :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorV b i j k l) ^ 2) =
        4 * t * J.termD / S ^ 2 +
          (12 / S ^ 4) * (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) := by
    have hsqV : ∀ i j k l : Fin n,
        (J.tensorV b i j k l) ^ 2 =
          ((b l * J.h3 i j k) + (b i * J.h3 j k l) + (b j * J.h3 k l i) + (b k * J.h3 l i j)) *
            J.tensorV b i j k l := fun i j k l => by
      rw [sq, ← hV_eq_cyc i j k l]
    simp_rw [hsqV]
    rw [sum4_cyclic_mul_symm (J.tensorV b) hV_sym_ij hV_sym_jk hV_sym_kl (fun i j k l => b l * J.h3 i j k)]
    have hinner :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (b l * J.h3 i j k) * J.tensorV b i j k l) =
          (S * (S - (n : ℝ))) * (∑ l : Fin n, (b l) ^ 2) +
            3 * (∑ i : Fin n, ∑ j : Fin n, (J.matB b i j) ^ 2) := by
      have hB_G :
          (∑ k : Fin n, ∑ l : Fin n, b k * b l * J.gramG k l) =
            ∑ i : Fin n, ∑ j : Fin n, (J.matB b i j) ^ 2 := by
        unfold gramG matB
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun l _ => by ring
      have ht_same :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (b l * J.h3 i j k) * (b l * J.h3 i j k)) =
            (S * (S - (n : ℝ))) * (∑ l : Fin n, (b l) ^ 2) := by
        have hr :
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                (b l * J.h3 i j k) * (b l * J.h3 i j k)) =
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (J.h3 i j k) ^ 2) * (∑ l : Fin n, (b l) ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hr, sum_h3_sq_eq J]
      have ht_k :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (b l * J.h3 i j k) * (b k * J.h3 l i j)) =
            ∑ i : Fin n, ∑ j : Fin n, (J.matB b i j) ^ 2 := by
        rw [← hB_G]
        unfold gramG
        calc
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (b l * J.h3 i j k) * (b k * J.h3 l i j))
              = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
                  (b l * J.h3 i j k) * (b k * J.h3 l i j) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin n, ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
                (b l * J.h3 i j k) * (b k * J.h3 l i j) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin n, ∑ l : Fin n, b k * b l * (∑ i : Fin n, ∑ j : Fin n, J.h3 i j k * J.h3 i j l) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => ?_
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [J.h3_perm_jki l i j]; ring
      have ht_j :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (b l * J.h3 i j k) * (b j * J.h3 k l i)) =
            ∑ i : Fin n, ∑ j : Fin n, (J.matB b i j) ^ 2 := by
        calc
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (b l * J.h3 i j k) * (b j * J.h3 k l i))
              = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
                  (b l * J.h3 i k j) * (b j * J.h3 l i k) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
                    Finset.sum_congr rfl fun l _ => ?_
                  rw [J.h3_perm_ikj i j k, J.h3_perm_jki k l i]
          _ = ∑ i : Fin n, ∑ j : Fin n, (J.matB b i j) ^ 2 := ht_k
      have ht_i :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (b l * J.h3 i j k) * (b i * J.h3 j k l)) =
            ∑ i : Fin n, ∑ j : Fin n, (J.matB b i j) ^ 2 := by
        calc
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (b l * J.h3 i j k) * (b i * J.h3 j k l))
              = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                  (b l * J.h3 j i k) * (b i * J.h3 k l j) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
                    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                  rw [J.h3_perm_jik i j k, J.h3_perm_jki j k l, J.h3_perm_jki k l j]
          _ = ∑ i : Fin n, ∑ j : Fin n, (J.matB b i j) ^ 2 := ht_j
      have hexp :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (b l * J.h3 i j k) * J.tensorV b i j k l) =
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                (b l * J.h3 i j k) * (b i * J.h3 j k l)) +
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                (b l * J.h3 i j k) * (b j * J.h3 k l i)) +
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                (b l * J.h3 i j k) * (b k * J.h3 l i j)) +
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                (b l * J.h3 i j k) * (b l * J.h3 i j k)) := by
        unfold tensorV
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [hexp, ht_i, ht_j, ht_k, ht_same]; ring
    rw [hinner, hb_sq]
    have hmatB_scale :
        (∑ i : Fin n, ∑ j : Fin n, (J.matB b i j) ^ 2) =
          (1 / S ^ 4) * (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) := by
      have hpt : ∀ i j : Fin n,
          J.matB b i j = (1 / S ^ 2) * J.matB (fun k => J.lam k * J.vecD k) i j := by
        intro i j; unfold matB; dsimp only [b]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hpt, mul_pow, ← Finset.mul_sum]
      ring
    rw [hmatB_scale]; dsimp only [t]; field_simp [hS0]; ring
  exact ⟨hVY, hVZ, hXV, huV, hVV⟩

/-- **Generalized Fourth-Order Cauchy–Schwarz Inequality (Theorem 3.2 with general weight `vhat`)**:
for any `CSCMinimalHypersurfaceJet n S` with `0 < n`, `n < S`, and any real parameters `u, vhat ∈ ℝ`,
setting `t = (S - n) / S > 0`,
`0 ≤ 3 (A - 2 B) + 4 u A - (3 / 2 + (4 t / n) u - 2 u² + 2 u) S f - 4 u f₃ (C / S)
     + (((2 + 3 / (8 n) + 3 / (2 n²)) t - (1 + 3 / n + 4 u / n)) t S³)
     + (4 vhat² - (12 + 8 u) vhat) (D / (t S²))
     + (12 vhat² / (t² S⁴)) ∑_{i,j} (∑_k h_{ijk} λ_k D_k)²
     - (1 / S²) (C - (t S / n) f₃)²`. -/
theorem generalized_fourth_order_cauchy_schwarz {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 0 < n) (hnS : (n : ℝ) < S) (u vhat : ℝ) :
    let t : ℝ := (S - (n : ℝ)) / S
    0 ≤
      3 * (J.termA - 2 * J.termB) + 4 * u * J.termA -
        (3 / 2 + (4 * t / (n : ℝ)) * u - 2 * u ^ 2 + 2 * u) * S * J.fDev -
        4 * u * J.f3 * (J.termC / S) +
        (((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
          (1 + 3 / (n : ℝ) + 4 * u / (n : ℝ))) * t * S ^ 3) +
        (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
        (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) *
          (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) -
        (1 / S ^ 2) * (J.termC - (t * S / (n : ℝ)) * J.f3) ^ 2 := by
  intro t
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos_r
  have hS : 0 < S := lt_trans hn_pos_r hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have ht_pos : 0 < t := div_pos (by linarith) hS
  have ht0 : t ≠ 0 := ne_of_gt ht_pos
  let b : Fin n → ℝ := fun l => J.lam l * J.vecD l / S ^ 2
  rcases J.fourth_order_contractions_XZY hn hS with ⟨hZZ, hXX, hXZ, hYY, huY, hXY, hZY⟩
  rcases J.fourth_order_contractions_u4_XZ hn hS with ⟨huZ, hXu⟩
  rcases J.fourth_order_contractions_V hS with ⟨hVY, hVZ, hXV, huV, hVV⟩
  let W : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
    J.u4 i j k l - u * J.tensorX i j k l + (vhat / t) * J.tensorV b i j k l +
      (3 * t / (4 * (n : ℝ))) * J.tensorY i j k l
  have hWZ :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, W i j k l * J.tensorZ i j k l) =
        -J.termC + (t * S / (n : ℝ)) * J.f3 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, W i j k l * J.tensorZ i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorZ i j k l) -
            u * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorZ i j k l) +
            (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorZ i j k l) +
            (3 * t / (4 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorZ i j k l * J.tensorY i j k l) := by
      dsimp only [W]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, huZ, hXZ, hVZ, hZY]; field_simp [hn0]; ring
  have hWW :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (W i j k l) ^ 2) =
        3 * (J.termA - 2 * J.termB) + 4 * u * J.termA -
          (3 / 2 + (4 * t / (n : ℝ)) * u - 2 * u ^ 2 + 2 * u) * S * J.fDev -
          4 * u * J.f3 * (J.termC / S) +
          (((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
            (1 + 3 / (n : ℝ) + 4 * u / (n : ℝ))) * t * S ^ 3) +
          (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
          (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) *
            (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (W i j k l) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.u4 i j k l) ^ 2) +
            u ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorX i j k l) ^ 2) +
            (vhat / t) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorV b i j k l) ^ 2) +
            (3 * t / (4 * (n : ℝ))) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorY i j k l) ^ 2) -
            2 * u * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.u4 i j k l) +
            2 * (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorV b i j k l) +
            2 * (3 * t / (4 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorY i j k l) -
            2 * u * (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorV b i j k l) -
            2 * u * (3 * t / (4 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorY i j k l) +
            2 * (vhat / t) * (3 * t / (4 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorY i j k l) := by
      dsimp only [W]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hu4_sq := J.sum_u4_sq_eq hn hS
    dsimp only at hu4_sq
    rw [hexp, hu4_sq, hXX, hVV, hYY, hXu, huV, huY, hXV, hXY, hVY]
    dsimp only [t] at *
    field_simp [hn0, hS0, ht0]; ring
  have hcs :=
    sq_sum_mul_le_sum_sq_mul_sum_sq
      (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n))
      (fun p => W p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun p => J.tensorZ p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hf4 : ∀ (g : Fin n → Fin n → Fin n → Fin n → ℝ),
      (∑ p : Fin n × Fin n × Fin n × Fin n, g p.1 p.2.1 p.2.2.1 p.2.2.2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g i j k l := by
    intro g
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Fintype.sum_prod_type _
  rw [hf4 (fun i j k l => W i j k l * J.tensorZ i j k l),
    hf4 (fun i j k l => (W i j k l) ^ 2),
    hf4 (fun i j k l => (J.tensorZ i j k l) ^ 2),
    hWZ, hZZ] at hcs
  have hdiv : (1 / S ^ 2) * (J.termC - (t * S / (n : ℝ)) * J.f3) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (W i j k l) ^ 2 := by
    have hneg_sq : (-J.termC + (t * S / (n : ℝ)) * J.f3) ^ 2 =
        (J.termC - (t * S / (n : ℝ)) * J.f3) ^ 2 := by ring
    rw [hneg_sq] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (div_nonneg zero_le_one (sq_nonneg S))
    have hr : (1 / S ^ 2) * ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (W i j k l) ^ 2) * S ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (W i j k l) ^ 2 := by
      field_simp [hS0]
    linarith
  rw [hWW] at hdiv
  linarith

/-! ## Master Quartic-Potential Bochner–Simons Inequality on `(0, tStar]` -/

/-- Concave-tangent upper bound on the fourth-order residual term on `(0, tStar]`. -/
theorem fourth_order_residual_tangent_bound {n : ℕ} {S : ℝ}
    (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hnS : (n : ℝ) < S)
    (tStar μ ν u vhat khat z0 wD Rub : ℝ)
    (htStar : (S - (n : ℝ)) / S ≤ tStar)
    (hv_pos : 0 < vhat)
    (hv_hi : vhat ≤ (3 + 2 * u) * ((n : ℝ) + 2) / (4 * (n : ℝ) + 2))
    (hwD_nn : 0 ≤ wD)
    (hwD_hi : 3 * ν * (4 + (8 / 3) * u) - 4 * (5 + (4 / 3) * u) * (2 * khat - khat ^ 2) ≤ wD)
    (hu0 : 0 ≤ u)
    (hRub_z0 :
      let ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
      let P0 : ℝ := ρ * wD
      let Q2 : ℝ := 24 * vhat ^ 2 * ρ / tStar
      P0 + Q2 * z0 ^ 2 ≤ Rub)
    (hRub_z1 :
      let ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
      let M_AB : ℝ := 5 + (4 / 3) * u
      let P0 : ℝ := ρ * wD
      let L1 : ℝ :=
        ρ * (8 * M_AB * khat ^ 2 - 2 * wD) +
          (1 / tStar) * (4 * vhat ^ 2 * (1 + 3 * ρ) - 4 * (3 + 2 * u) * vhat)
      let Q2 : ℝ := 24 * vhat ^ 2 * ρ / tStar
      (P0 + Q2 * z0 ^ 2) + (1 / 2) * (L1 - 2 * Q2 * z0) ≤ Rub)
    (hGrad : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0) :
    let t : ℝ := (S - (n : ℝ)) / S
    let γ : ℝ := 4 + (8 / 3) * u
    let M_AB : ℝ := 5 + (4 / 3) * u
    let JD : ℝ := ∑ l : Fin n, (J.vecD l) ^ 2 / (S + (2 * (n : ℝ) / ((n : ℝ) + 2)) * (J.lam l) ^ 2)
    let Hnorm : ℝ := ∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2
    (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
        3 * ν * γ * (J.sumDSq / S) +
        (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) * Hnorm -
        4 * M_AB * JD ≤
      t * S ^ 3 * Rub * J.phiStarMuSq μ := by
  intro t γ M_AB JD Hnorm
  have hn_pos : 0 < n := by omega
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by linarith
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos_r
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := ne_of_gt hn2_pos
  have h4n2_pos : (0 : ℝ) < 4 * (n : ℝ) + 2 := by linarith
  have h4n2_ne : 4 * (n : ℝ) + 2 ≠ 0 := ne_of_gt h4n2_pos
  have hS : 0 < S := lt_trans hn_pos_r hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have ht_pos : 0 < t := div_pos (by linarith) hS
  have ht0 : t ≠ 0 := ne_of_gt ht_pos
  have htStar_pos : 0 < tStar := lt_of_lt_of_le ht_pos htStar
  have htStar0 : tStar ≠ 0 := ne_of_gt htStar_pos
  have hM_pos : 0 < M_AB := by dsimp only [M_AB]; linarith
  rcases eq_or_lt_of_le (J.phiStarMuSq_nonneg μ) with hphi0 | hphi_pos
  · have hDl0 : ∀ l : Fin n, J.vecD l = 0 := by
      intro l
      have hd := J.vecD_sq_le_diag hn_pos hS μ hGrad l
      rw [← hphi0] at hd
      exact sq_eq_zero_iff.mp (le_antisymm (by simpa using hd) (sq_nonneg _))
    have hsumD0 : J.sumDSq = 0 := by unfold sumDSq; simp [hDl0]
    have hD0 : J.termD = 0 := by unfold termD; simp [hDl0]
    have hH0 : Hnorm = 0 := by dsimp only [Hnorm]; unfold matB; simp [hDl0]
    have hJD0 : JD = 0 := by dsimp only [JD]; simp [hDl0]
    rw [← hphi0, hsumD0, hD0, hH0, hJD0]
    simp
  · have hphi_ne : J.phiStarMuSq μ ≠ 0 := ne_of_gt hphi_pos
    have hJD_lb :
        (2 * khat - khat ^ 2) * (J.sumDSq / S) -
            (2 * (n : ℝ) / ((n : ℝ) + 2)) * khat ^ 2 * (J.termD / S ^ 2) ≤ JD := by
      dsimp only [JD]
      unfold sumDSq termD
      simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      set v : ℝ := S + (2 * (n : ℝ) / ((n : ℝ) + 2)) * (J.lam l) ^ 2
      have hv_l : 0 < v := add_pos_of_pos_of_nonneg hS
        (mul_nonneg (div_nonneg (by linarith) (le_of_lt hn2_pos)) (sq_nonneg _))
      have hv_ne : v ≠ 0 := ne_of_gt hv_l
      have hsq_k : 0 ≤ (1 - (khat / S) * v) ^ 2 / v :=
        div_nonneg (sq_nonneg _) (le_of_lt hv_l)
      have hid_l :
          (J.vecD l) ^ 2 / v -
            ((2 * khat - khat ^ 2) * ((J.vecD l) ^ 2 / S) -
              (2 * (n : ℝ) / ((n : ℝ) + 2)) * khat ^ 2 * ((J.lam l) ^ 2 * (J.vecD l) ^ 2 / S ^ 2)) =
            (J.vecD l) ^ 2 * ((1 - (khat / S) * v) ^ 2 / v) := by
        dsimp only [v]
        field_simp [hS0, hn2_ne, hv_ne]; ring
      have hnn : 0 ≤ (J.vecD l) ^ 2 * ((1 - (khat / S) * v) ^ 2 / v) :=
        mul_nonneg (sq_nonneg _) hsq_k
      linarith
    have hH_ub := J.gram_lam_vecD_bound hn_pos hS μ hGrad hphi_pos
    have htS_eq : S - (n : ℝ) = t * S := by dsimp only [t]; field_simp [hS0]
    change Hnorm ≤ _ at hH_ub
    rw [htS_eq] at hH_ub
    have h217 := J.weighted_vecD_bound hn_pos hS μ hGrad
    rw [htS_eq] at h217
    have h217_split :
        (((n : ℝ) + 2) / (n : ℝ)) * S * J.sumDSq + 2 * J.termD =
          ∑ i : Fin n, ((((n : ℝ) + 2) / (n : ℝ)) * S + 2 * (J.lam i) ^ 2) * (J.vecD i) ^ 2 := by
      unfold sumDSq termD
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [← h217_split] at h217
    set z : ℝ := J.termD / (t * S ^ 5 * J.phiStarMuSq μ)
    have hD_nn : 0 ≤ J.termD := Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsumD_nn : 0 ≤ J.sumDSq := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hz_nn : 0 ≤ z := div_nonneg hD_nn
      (mul_pos (mul_pos ht_pos (pow_pos hS 5)) hphi_pos).le
    have hz_half : z ≤ 1 / 2 := by
      have h1 : 2 * J.termD ≤ t * S * S ^ 4 * J.phiStarMuSq μ := by
        have hnn1 : 0 ≤ (((n : ℝ) + 2) / (n : ℝ)) * S * J.sumDSq :=
          mul_nonneg (mul_nonneg (div_nonneg (by linarith) (le_of_lt hn_pos_r)) (le_of_lt hS)) hsumD_nn
        linarith [h217, hnn1]
      dsimp only [z]
      rw [div_le_iff₀ (mul_pos (mul_pos ht_pos (pow_pos hS 5)) hphi_pos)]
      linarith [show t * S * S ^ 4 = t * S ^ 5 by ring]
    set ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
    have hρ_pos : 0 < ρ := div_pos hn_pos_r hn2_pos
    have hsumD_ub : J.sumDSq / S ≤ ρ * t * S ^ 3 * J.phiStarMuSq μ * (1 - 2 * z) := by
      have hfac_pos : 0 < (((n : ℝ) + 2) / (n : ℝ)) * S ^ 2 :=
        mul_pos (div_pos hn2_pos hn_pos_r) (sq_pos_of_pos hS)
      have hmul217 :
          (((n : ℝ) + 2) / (n : ℝ)) * S ^ 2 * (J.sumDSq / S) ≤
            (((n : ℝ) + 2) / (n : ℝ)) * S ^ 2 * (ρ * t * S ^ 3 * J.phiStarMuSq μ * (1 - 2 * z)) := by
        have hl : (((n : ℝ) + 2) / (n : ℝ)) * S ^ 2 * (J.sumDSq / S) =
            (((n : ℝ) + 2) / (n : ℝ)) * S * J.sumDSq := by field_simp [hS0]
        have hr : (((n : ℝ) + 2) / (n : ℝ)) * S ^ 2 * (ρ * t * S ^ 3 * J.phiStarMuSq μ * (1 - 2 * z)) =
            t * S * S ^ 4 * J.phiStarMuSq μ - 2 * J.termD := by
          dsimp only [ρ, z]; field_simp [hn0, hn2_ne, hS0, ht0, hphi_ne]
        rw [hl, hr]; linarith [h217]
      exact le_of_mul_le_mul_left hmul217 hfac_pos
    have hD_eq : J.termD = z * t * S ^ 5 * J.phiStarMuSq μ := by
      dsimp only [z]; field_simp [ht0, hS0, hphi_ne]
    -- Replace `z` by an atomic variable `zVal` so `linarith` and `ring` never unfold `J.termD / ...`!
    obtain ⟨zVal, rfl⟩ : ∃ zVal : ℝ, zVal = z := ⟨z, rfl⟩
    clear_value z
    have hstep_R1 :
        (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
            3 * ν * γ * (J.sumDSq / S) +
            (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) * Hnorm -
            4 * M_AB * JD ≤
          (t * S ^ 3 * J.phiStarMuSq μ) *
            (ρ * wD * (1 - 2 * z) + 8 * ρ * M_AB * khat ^ 2 * z +
              (z / t) * (4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) - 4 * (3 + 2 * u) * vhat)) := by
      have hc1 : 0 ≤ 12 * vhat ^ 2 / (t ^ 2 * S ^ 4) :=
        div_nonneg (by positivity) (mul_nonneg (sq_nonneg t) (by positivity))
      have hmH := mul_le_mul_of_nonneg_left hH_ub hc1
      have hmJD := mul_le_mul_of_nonneg_left hJD_lb (by linarith : 0 ≤ 4 * M_AB)
      have hsumD_wD :
          (3 * ν * γ - 4 * M_AB * (2 * khat - khat ^ 2)) * (J.sumDSq / S) ≤
            wD * (ρ * t * S ^ 3 * J.phiStarMuSq μ * (1 - 2 * z)) := by
        have h1 : (3 * ν * γ - 4 * M_AB * (2 * khat - khat ^ 2)) * (J.sumDSq / S) ≤
            wD * (J.sumDSq / S) :=
          mul_le_mul_of_nonneg_right (by dsimp only [γ, M_AB]; exact hwD_hi)
            (div_nonneg hsumD_nn (le_of_lt hS))
        have h2 : wD * (J.sumDSq / S) ≤ wD * (ρ * t * S ^ 3 * J.phiStarMuSq μ * (1 - 2 * z)) :=
          mul_le_mul_of_nonneg_left hsumD_ub hwD_nn
        exact le_trans h1 h2
      have halg_R :
          (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
            wD * (ρ * t * S ^ 3 * J.phiStarMuSq μ * (1 - 2 * z)) +
            (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) *
              (((n : ℝ) / ((n : ℝ) + 2)) * (t * S) * S * J.termD -
                (2 * (n : ℝ) / ((n : ℝ) + 2)) * (J.termD ^ 2 / (S ^ 3 * J.phiStarMuSq μ))) +
            4 * M_AB * ((2 * (n : ℝ) / ((n : ℝ) + 2)) * khat ^ 2 * (J.termD / S ^ 2)) =
          (t * S ^ 3 * J.phiStarMuSq μ) *
            (ρ * wD * (1 - 2 * z) + 8 * ρ * M_AB * khat ^ 2 * z +
              (z / t) * (4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) - 4 * (3 + 2 * u) * vhat)) := by
        dsimp only [ρ]
        rw [hD_eq]
        field_simp [hn2_ne, hS0, ht0, hphi_ne]; ring
      linarith [hmH, hmJD, hsumD_wD, halg_R]
    have hv_bracket_nonpos :
        4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) - 4 * (3 + 2 * u) * vhat ≤ 0 := by
      have h13ρ : 1 + 3 * ρ = (4 * (n : ℝ) + 2) / ((n : ℝ) + 2) := by
        dsimp only [ρ]; field_simp [hn2_ne]; ring
      have hv_prod : vhat * (1 + 3 * ρ) ≤ 3 + 2 * u := by
        rw [h13ρ]
        have hm := mul_le_mul_of_nonneg_right hv_hi (div_nonneg (le_of_lt h4n2_pos) (le_of_lt hn2_pos))
        have hr : ((3 + 2 * u) * ((n : ℝ) + 2) / (4 * (n : ℝ) + 2)) *
            ((4 * (n : ℝ) + 2) / ((n : ℝ) + 2)) = 3 + 2 * u := by
          field_simp [hn2_ne, h4n2_ne]
        linarith
      have h6ρz : 0 ≤ vhat * (6 * ρ * z) :=
        mul_nonneg (le_of_lt hv_pos) (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hρ_pos)) hz_nn)
      have hstep : vhat * (1 + 3 * ρ - 6 * ρ * z) ≤ 3 + 2 * u := by
        have hexp : vhat * (1 + 3 * ρ - 6 * ρ * z) = vhat * (1 + 3 * ρ) - vhat * (6 * ρ * z) := by ring
        linarith
      have hmul4 : (4 * vhat) * (vhat * (1 + 3 * ρ - 6 * ρ * z)) ≤ (4 * vhat) * (3 + 2 * u) :=
        mul_le_mul_of_nonneg_left hstep (by linarith)
      linarith [show (4 * vhat) * (vhat * (1 + 3 * ρ - 6 * ρ * z)) =
        4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) by ring,
        show (4 * vhat) * (3 + 2 * u) = 4 * (3 + 2 * u) * vhat by ring]
    have ht_inv_ge : 1 / tStar ≤ 1 / t := one_div_le_one_div_of_le ht_pos htStar
    have hz_t_le :
        (z / t) * (4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) - 4 * (3 + 2 * u) * vhat) ≤
          (z / tStar) * (4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) - 4 * (3 + 2 * u) * vhat) := by
      have hzt : z * (1 / tStar) ≤ z * (1 / t) := mul_le_mul_of_nonneg_left ht_inv_ge hz_nn
      have hdiff_nn :
          0 ≤ (z * (1 / t) - z * (1 / tStar)) *
            (-(4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) - 4 * (3 + 2 * u) * vhat)) :=
        mul_nonneg (by linarith) (by linarith)
      have hrew1 : z / t = z * (1 / t) := div_eq_mul_one_div z t
      have hrew2 : z / tStar = z * (1 / tStar) := div_eq_mul_one_div z tStar
      rw [hrew1, hrew2]
      have hmul_sub :
          (z * (1 / t) - z * (1 / tStar)) *
              (-(4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) - 4 * (3 + 2 * u) * vhat)) =
            (z * (1 / tStar)) * (4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) - 4 * (3 + 2 * u) * vhat) -
              (z * (1 / t)) * (4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) - 4 * (3 + 2 * u) * vhat) := by
        ring
      linarith
    set P0 : ℝ := ρ * wD
    set L1 : ℝ := ρ * (8 * M_AB * khat ^ 2 - 2 * wD) +
      (1 / tStar) * (4 * vhat ^ 2 * (1 + 3 * ρ) - 4 * (3 + 2 * u) * vhat)
    set Q2 : ℝ := 24 * vhat ^ 2 * ρ / tStar
    have hQ2_nn : 0 ≤ Q2 := div_nonneg (mul_nonneg (by positivity) (le_of_lt hρ_pos)) (le_of_lt htStar_pos)
    have he0 : P0 + Q2 * z0 ^ 2 ≤ Rub := hRub_z0
    have he1 : (P0 + Q2 * z0 ^ 2) + (1 / 2) * (L1 - 2 * Q2 * z0) ≤ Rub := hRub_z1
    have htan :
        P0 * (1 - 2 * z) + 8 * ρ * M_AB * khat ^ 2 * z +
            (z / tStar) * (4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) - 4 * (3 + 2 * u) * vhat) ≤
          (P0 + Q2 * z0 ^ 2) + (L1 - 2 * Q2 * z0) * z := by
      have hid :
          ((P0 + Q2 * z0 ^ 2) + (L1 - 2 * Q2 * z0) * z) -
            (P0 * (1 - 2 * z) + 8 * ρ * M_AB * khat ^ 2 * z +
              (z / tStar) * (4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) - 4 * (3 + 2 * u) * vhat)) =
            Q2 * (z - z0) ^ 2 := by
        dsimp only [P0, L1, Q2]; field_simp [htStar0]; ring
      have hsq_z : 0 ≤ Q2 * (z - z0) ^ 2 := mul_nonneg hQ2_nn (sq_nonneg _)
      linarith
    clear_value P0 L1 Q2
    have hlin_ub : (P0 + Q2 * z0 ^ 2) + (L1 - 2 * Q2 * z0) * z ≤ Rub := by
      have hconv :
          (P0 + Q2 * z0 ^ 2) + (L1 - 2 * Q2 * z0) * z =
            (1 - 2 * z) * (P0 + Q2 * z0 ^ 2) + (2 * z) * ((P0 + Q2 * z0 ^ 2) + (1 / 2) * (L1 - 2 * Q2 * z0)) := by
        ring
      have hm1 : (1 - 2 * z) * (P0 + Q2 * z0 ^ 2) ≤ (1 - 2 * z) * Rub :=
        mul_le_mul_of_nonneg_left he0 (by linarith)
      have hm2 : (2 * z) * ((P0 + Q2 * z0 ^ 2) + (1 / 2) * (L1 - 2 * Q2 * z0)) ≤ (2 * z) * Rub :=
        mul_le_mul_of_nonneg_left he1 (by linarith)
      have hsum_r : (1 - 2 * z) * Rub + (2 * z) * Rub = Rub := by ring
      rw [hconv, ← hsum_r]
      exact add_le_add hm1 hm2
    have htot_z :
        P0 * (1 - 2 * z) + 8 * ρ * M_AB * khat ^ 2 * z +
            (z / t) * (4 * vhat ^ 2 * (1 + 3 * ρ - 6 * ρ * z) - 4 * (3 + 2 * u) * vhat) ≤ Rub := by
      linarith [hz_t_le, htan, hlin_ub]
    have hfac_pos : 0 ≤ t * S ^ 3 * J.phiStarMuSq μ :=
      mul_nonneg (mul_nonneg (le_of_lt ht_pos) (pow_nonneg (le_of_lt hS) 3)) (le_of_lt hphi_pos)
    exact le_trans hstep_R1 (by
      have hm := mul_le_mul_of_nonneg_left htot_z hfac_pos
      simpa [mul_comm Rub, mul_left_comm Rub, mul_assoc] using hm)

/-- Algebraic monotonicity of `c_0(t) + s · c_s(t)` on `0 < t ≤ tStar` for `n ≥ 4`, `s ∈ [0, 1]`,
`u ∈ [0, 1]`, and `μ ∈ [1, 2]`. -/
private theorem c0s_monotone_in_t (nr t tStar u μ s : ℝ)
    (hn4 : 4 ≤ nr) (ht_pos : 0 < t) (htStar : t ≤ tStar)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hμ1 : 1 ≤ μ) (hμ2 : μ ≤ 2)
    (hs_nn : 0 ≤ s) (hs_le1 : s ≤ 1) :
    ((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) * t -
        (1 - 1 / nr + 4 * u / (3 * nr))) +
      s * ((4 + (8 / 3) * u) * (1 - μ) - t / nr ^ 2 +
        (μ * (4 + (8 / 3) * u) - 2 * u + t / nr) ^ 2 / (15 + 4 * u + t)) ≤
    ((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) * tStar -
        (1 - 1 / nr + 4 * u / (3 * nr))) +
      s * ((4 + (8 / 3) * u) * (1 - μ) - tStar / nr ^ 2 +
        (μ * (4 + (8 / 3) * u) - 2 * u + tStar / nr) ^ 2 / (15 + 4 * u + tStar)) := by
  have hn_pos : 0 < nr := by linarith
  have hn0 : nr ≠ 0 := ne_of_gt hn_pos
  have htStar_pos : 0 < tStar := lt_of_lt_of_le ht_pos htStar
  set γ : ℝ := 4 + (8 / 3) * u
  set A0 : ℝ := μ * γ - 2 * u
  set B0 : ℝ := 15 + 4 * u
  have hBt_pos : 0 < B0 + t := by dsimp only [B0]; linarith
  have hBts_pos : 0 < B0 + tStar := by dsimp only [B0]; linarith
  have hBt0 : B0 + t ≠ 0 := ne_of_gt hBt_pos
  have hBts0 : B0 + tStar ≠ 0 := ne_of_gt hBts_pos
  have hAB_lo : -15 ≤ A0 - B0 / nr := by
    have hBn : B0 / nr ≤ 19 / 4 := by
      rw [div_le_iff₀ hn_pos]; dsimp only [B0]; nlinarith [hu1, hn4]
    have hA_lo : 2 ≤ A0 := by
      dsimp only [A0, γ]; nlinarith [hμ1, hu0, hu1]
    linarith
  have hAB_hi : A0 - B0 / nr ≤ 15 := by
    have hBn_nn : 0 ≤ B0 / nr := div_nonneg (by dsimp only [B0]; linarith) (le_of_lt hn_pos)
    have hA_hi : A0 ≤ 34 / 3 := by
      dsimp only [A0, γ]; nlinarith [hμ2, hu0, hu1]
    linarith
  have hB225 : (225 : ℝ) ≤ (B0 + tStar) * (B0 + t) := by
    dsimp only [B0]; nlinarith [hu0, ht_pos, htStar_pos]
  clear_value A0 B0
  have hdiff_id :
      (-tStar / nr ^ 2 + (A0 + tStar / nr) ^ 2 / (B0 + tStar)) -
        (-t / nr ^ 2 + (A0 + t / nr) ^ 2 / (B0 + t)) =
        -(tStar - t) * ((A0 - B0 / nr) ^ 2 / ((B0 + tStar) * (B0 + t))) := by
    field_simp [hn0, hBt0, hBts0]; ring
  have hsq_le : (A0 - B0 / nr) ^ 2 ≤ (B0 + tStar) * (B0 + t) := by
    have h225 : (A0 - B0 / nr) ^ 2 ≤ 225 := by nlinarith [hAB_lo, hAB_hi]
    exact le_trans h225 hB225
  have hrat_le1 : (A0 - B0 / nr) ^ 2 / ((B0 + tStar) * (B0 + t)) ≤ 1 := by
    rw [div_le_iff₀ (mul_pos hBts_pos hBt_pos)]; linarith [hsq_le]
  have hrat_nn : 0 ≤ (A0 - B0 / nr) ^ 2 / ((B0 + tStar) * (B0 + t)) :=
    div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hBts_pos hBt_pos))
  have hprod_le1 : s * ((A0 - B0 / nr) ^ 2 / ((B0 + tStar) * (B0 + t))) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hrat_le1 hs_nn) (by linarith)
  have hc0_slope : (1 : ℝ) ≤ 2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2) := by
    have h1 : 0 ≤ 3 / (8 * nr) := div_nonneg (by norm_num) (by linarith)
    have h2 : 0 ≤ 3 / (2 * nr ^ 2) := div_nonneg (by norm_num) (by positivity)
    linarith
  have htot_diff :
      (((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) * tStar - (1 - 1 / nr + 4 * u / (3 * nr))) +
        s * (γ * (1 - μ) - tStar / nr ^ 2 + (A0 + tStar / nr) ^ 2 / (B0 + tStar))) -
      (((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) * t - (1 - 1 / nr + 4 * u / (3 * nr))) +
        s * (γ * (1 - μ) - t / nr ^ 2 + (A0 + t / nr) ^ 2 / (B0 + t))) =
      (tStar - t) *
        ((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) -
          s * ((A0 - B0 / nr) ^ 2 / ((B0 + tStar) * (B0 + t)))) := by
    linear_combination s * hdiff_id
  have hfac_nn :
      0 ≤ (tStar - t) *
        ((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) -
          s * ((A0 - B0 / nr) ^ 2 / ((B0 + tStar) * (B0 + t)))) :=
    mul_nonneg (by linarith) (by linarith [hc0_slope, hprod_le1])
  linarith [htot_diff, hfac_nn]

/-- **Master Quartic-Potential Bochner–Simons Inequality (`master_quartic_bochner_simons_bound`)**:
at any Omori–Yau critical limit jet `J : CSCMinimalHypersurfaceJet n S` (`n ≥ 4`, `S > n`,
`0 < t = (S - n) / S ≤ tStar ≤ 1 / 2`) of a quartic auxiliary potential with effective gradient
multiplier `μ ∈ [1, 2]` (`∀ k, ∑_i q_{μ, i} h_{iik} = 0`) and effective Hessian-Laplacian
multiplier `ν ∈ ℝ` (`-(S - n) S f₄ + S (2 A + B) - μ (-(S - n) f₃² + 2 f₃ C) - 3 ν ∑ D_l² ≤ 0`),
for every choice of rational/real test parameters `u ∈ [0, 1]`, `khat ∈ [0, 1]`, `z0 ∈ [0, 1 / 2]`,
`0 < vhat ≤ (3 + 2 u) (n + 2) / (4 n + 2)`, `wD ≥ 0`, and `Rub ≥ 0` satisfying the concave-tangent
dominance conditions at `tStar`, the dimensionless invariants `x = f / S²`, `s = f₃² / S³`, and
`φ = |φ_{*,μ}|²` satisfy the `tStar`-evaluated inequality
`0 ≤ c₀(u, tStar, n) + s · c_s(u, μ, tStar, n) + c_x(u, tStar, n) · x + Rub · φ`. -/
theorem master_quartic_bochner_simons_bound {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hnS : (n : ℝ) < S)
    (tStar μ ν u vhat khat z0 wD Rub : ℝ)
    (htStar : (S - (n : ℝ)) / S ≤ tStar) (htStar_half : tStar ≤ 1 / 2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hμ1 : 1 ≤ μ) (hμ2 : μ ≤ 2)
    (hk0 : 0 ≤ khat) (hk1 : khat ≤ 1)
    (hz0_lo : 0 ≤ z0) (hz0_hi : z0 ≤ 1 / 2)
    (hv_pos : 0 < vhat)
    (hv_hi : vhat ≤ (3 + 2 * u) * ((n : ℝ) + 2) / (4 * (n : ℝ) + 2))
    (hwD_nn : 0 ≤ wD)
    (hwD_hi : 3 * ν * (4 + (8 / 3) * u) - 4 * (5 + (4 / 3) * u) * (2 * khat - khat ^ 2) ≤ wD)
    (hRub_nn : 0 ≤ Rub)
    (hRub_z0 :
      let ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
      let P0 : ℝ := ρ * wD
      let Q2 : ℝ := 24 * vhat ^ 2 * ρ / tStar
      P0 + Q2 * z0 ^ 2 ≤ Rub)
    (hRub_z1 :
      let ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
      let M_AB : ℝ := 5 + (4 / 3) * u
      let P0 : ℝ := ρ * wD
      let L1 : ℝ :=
        ρ * (8 * M_AB * khat ^ 2 - 2 * wD) +
          (1 / tStar) * (4 * vhat ^ 2 * (1 + 3 * ρ) - 4 * (3 + 2 * u) * vhat)
      let Q2 : ℝ := 24 * vhat ^ 2 * ρ / tStar
      (P0 + Q2 * z0 ^ 2) + (1 / 2) * (L1 - 2 * Q2 * z0) ≤ Rub)
    (hGrad : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0)
    (hLap :
      -(S - (n : ℝ)) * S * J.f4 + S * (2 * J.termA + J.termB) -
        μ * (-(S - (n : ℝ)) * J.f3 ^ 2 + 2 * J.f3 * J.termC) - 3 * ν * J.sumDSq ≤ 0) :
    0 ≤
      ((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * tStar -
          (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) +
        (J.f3 ^ 2 / S ^ 3) *
          ((4 + (8 / 3) * u) * (1 - μ) - tStar / (n : ℝ) ^ 2 +
            (μ * (4 + (8 / 3) * u) - 2 * u + tStar / (n : ℝ)) ^ 2 / (15 + 4 * u + tStar)) +
        ((-(3 / 2) + 2 * u ^ 2 - 2 * u) / tStar + 4 + (8 / 3) * u - 4 * u / (n : ℝ)) *
          (J.fDev / S ^ 2) +
        Rub * J.phiStarMuSq μ := by
  have hn_pos : 0 < n := by omega
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by linarith
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos_r
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := ne_of_gt hn2_pos
  have h4n2_pos : (0 : ℝ) < 4 * (n : ℝ) + 2 := by linarith
  have h4n2_ne : 4 * (n : ℝ) + 2 ≠ 0 := ne_of_gt h4n2_pos
  have hS : 0 < S := lt_trans hn_pos_r hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have _ := hk0; have _ := hk1; have _ := hz0_lo; have _ := hz0_hi
  -- Step 1: Instantiate fourth-order Cauchy–Schwarz, cubic trace bound, and fourth-order residual
  -- tangent bound before making `t`, `JD`, `Hnorm` opaque!
  have h32 := J.generalized_fourth_order_cauchy_schwarz hn_pos hnS u vhat
  dsimp only at h32
  have h22 := J.cubic_trace_cauchy_schwarz_bound hn_pos hS
  set t : ℝ := (S - (n : ℝ)) / S
  set JD : ℝ := ∑ l : Fin n, (J.vecD l) ^ 2 / (S + (2 * (n : ℝ) / ((n : ℝ) + 2)) * (J.lam l) ^ 2)
  set Hnorm : ℝ := ∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2
  have ht_pos : 0 < t := div_pos (by linarith) hS
  have ht0 : t ≠ 0 := ne_of_gt ht_pos
  have htStar_pos : 0 < tStar := lt_of_lt_of_le ht_pos htStar
  have htStar0 : tStar ≠ 0 := ne_of_gt htStar_pos
  have htS_eq : S - (n : ℝ) = t * S := by dsimp only [t]; field_simp [hS0]
  have hSn_eq : S * (S - (n : ℝ)) = t * S ^ 2 := by rw [htS_eq]; ring
  set γ : ℝ := 4 + (8 / 3) * u
  set M_AB : ℝ := 5 + (4 / 3) * u
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hM_pos : 0 < M_AB := by dsimp only [M_AB]; linarith
  have hR_bound :
      (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
          3 * ν * γ * (J.sumDSq / S) +
          (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) * Hnorm -
          4 * M_AB * JD ≤
        t * S ^ 3 * Rub * J.phiStarMuSq μ :=
    J.fourth_order_residual_tangent_bound hn hnS tStar μ ν u vhat khat z0 wD Rub
      htStar hv_pos hv_hi hwD_nn hwD_hi hu0 hRub_z0 hRub_z1 hGrad
  have hf4_eq : J.f4 = J.fDev + J.f3 ^ 2 / S + S ^ 2 / (n : ℝ) := by
    have hfd := J.fDev_eq hn_pos hS; linarith
  have hfDev_nn : 0 ≤ J.fDev := J.fDev_nonneg
  have hf3_cube : J.f3 ^ 2 ≤ S ^ 3 := J.f3_sq_le_cube hn_pos hS
  rw [hSn_eq] at h22
  have hLap' := hLap
  rw [hf4_eq, htS_eq] at hLap'
  set f3v : ℝ := J.f3
  set fDevv : ℝ := J.fDev
  set phiv : ℝ := J.phiStarMuSq μ
  -- Freeze `t`, `JD`, `Hnorm`, `f3v`, `fDevv`, and `phiv` so tactics never unfold `Finset.sum`s!
  clear_value t JD Hnorm f3v fDevv phiv
  have hLap_scaled :
      0 ≤ -(γ / S) *
        (-(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / (n : ℝ)) +
          S * (2 * J.termA + J.termB) -
          μ * (-(t * S) * f3v ^ 2 + 2 * f3v * J.termC) - 3 * ν * J.sumDSq) := by
    have hdiv_nn : 0 ≤ γ / S := div_nonneg (le_of_lt hγ_pos) (le_of_lt hS)
    have hnp := mul_nonpos_of_nonneg_of_nonpos hdiv_nn hLap'
    simpa only [neg_mul] using neg_nonneg.mpr hnp
  have hAB_lb :
      (3 * J.termC ^ 2) / (t * S ^ 2) + 4 * JD ≤ J.termA + 2 * J.termB := by
    have hts2 : 0 < t * S ^ 2 := mul_pos ht_pos (sq_pos_of_pos hS)
    have hdiv := (div_le_iff₀ hts2).mpr h22
    linarith
  -- Step 2: Maximize over `termC` by completing the square!
  have hcomb_C :
      0 ≤
        ((-(3 / 2) + (4 + (8 / 3) * u - 4 * u / (n : ℝ)) * t + 2 * u ^ 2 - 2 * u) * S * fDevv) +
          (((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) * t * S ^ 3) +
          (γ * (1 - μ) * t * f3v ^ 2 - (t ^ 2 / (n : ℝ) ^ 2) * f3v ^ 2 +
            t * ((μ * γ - 2 * u + t / (n : ℝ)) ^ 2 / (15 + 4 * u + t)) * f3v ^ 2) +
          ((4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
            3 * ν * γ * (J.sumDSq / S) +
            (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) * Hnorm -
            4 * M_AB * JD) := by
    have hden_C : 0 < 15 + 4 * u + t := by linarith
    have hden_C0 : 15 + 4 * u + t ≠ 0 := ne_of_gt hden_C
    have hsq_C :
        0 ≤ ((15 + 4 * u + t) / t) *
          (J.termC / S - (t * (μ * γ - 2 * u + t / (n : ℝ)) / (15 + 4 * u + t)) * f3v) ^ 2 :=
      mul_nonneg (div_nonneg (le_of_lt hden_C) (le_of_lt ht_pos)) (sq_nonneg _)
    have hAB_diff :
        0 ≤ M_AB * (J.termA + 2 * J.termB - ((3 * J.termC ^ 2) / (t * S ^ 2) + 4 * JD)) :=
      mul_nonneg (le_of_lt hM_pos) (by linarith [hAB_lb])
    have hid_C :
        -4 * u * f3v * (J.termC / S) -
          (1 / S ^ 2) * (J.termC - (t * S / (n : ℝ)) * f3v) ^ 2 +
          (γ / S) * (μ * (2 * f3v * J.termC)) -
          M_AB * ((3 * J.termC ^ 2) / (t * S ^ 2)) +
          ((15 + 4 * u + t) / t) *
            (J.termC / S - (t * (μ * γ - 2 * u + t / (n : ℝ)) / (15 + 4 * u + t)) * f3v) ^ 2 =
        -(t ^ 2 / (n : ℝ) ^ 2) * f3v ^ 2 +
          t * ((μ * γ - 2 * u + t / (n : ℝ)) ^ 2 / (15 + 4 * u + t)) * f3v ^ 2 := by
      have hM3 : 3 * M_AB = 15 + 4 * u := by dsimp only [M_AB]; ring
      clear_value γ M_AB
      have h1 : M_AB * ((3 * J.termC ^ 2) / (t * S ^ 2)) =
          ((15 + 4 * u) / t) * (J.termC / S) ^ 2 := by
        rw [show M_AB * ((3 * J.termC ^ 2) / (t * S ^ 2)) =
          ((3 * M_AB) / t) * (J.termC / S) ^ 2 by field_simp [ht0, hS0], hM3]
      rw [h1]
      field_simp [hn0, hS0, ht0, hden_C0]
      ring
    have hid_base :
        (3 * (J.termA - 2 * J.termB) + 4 * u * J.termA -
            (3 / 2 + (4 * t / (n : ℝ)) * u - 2 * u ^ 2 + 2 * u) * S * fDevv +
            (((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
              (1 + 3 / (n : ℝ) + 4 * u / (n : ℝ))) * t * S ^ 3)) +
          (-(γ / S) *
            (-(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / (n : ℝ)) +
              S * (2 * J.termA + J.termB) -
              μ * (-(t * S) * f3v ^ 2) - 3 * ν * J.sumDSq)) +
          M_AB * (J.termA + 2 * J.termB - 4 * JD) =
        ((-(3 / 2) + (4 + (8 / 3) * u - 4 * u / (n : ℝ)) * t + 2 * u ^ 2 - 2 * u) * S * fDevv) +
          (((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) * t * S ^ 3) +
          γ * (1 - μ) * t * f3v ^ 2 +
          (3 * ν * γ * (J.sumDSq / S) - 4 * M_AB * JD) := by
      dsimp only [γ, M_AB]
      field_simp [hn0, hS0]
      ring
    have hid_split :
        (-(γ / S) *
          (-(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / (n : ℝ)) +
            S * (2 * J.termA + J.termB) -
            μ * (-(t * S) * f3v ^ 2 + 2 * f3v * J.termC) - 3 * ν * J.sumDSq)) +
        M_AB * (J.termA + 2 * J.termB - ((3 * J.termC ^ 2) / (t * S ^ 2) + 4 * JD)) =
        (-(γ / S) *
          (-(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / (n : ℝ)) +
            S * (2 * J.termA + J.termB) -
            μ * (-(t * S) * f3v ^ 2) - 3 * ν * J.sumDSq)) +
        (γ / S) * (μ * (2 * f3v * J.termC)) +
        M_AB * (J.termA + 2 * J.termB - 4 * JD) -
        M_AB * ((3 * J.termC ^ 2) / (t * S ^ 2)) := by
      ring
    linarith [h32, hLap_scaled, hAB_diff, hsq_C, hid_split, hid_C, hid_base]
  -- Step 4: Divide by `t * S³ > 0` and apply `t`-monotonicity on `(0, tStar]` for `c_x` and `c_0 + s * c_s`!
  have hnorm_t :
      0 ≤
        ((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) +
          (f3v ^ 2 / S ^ 3) *
            (γ * (1 - μ) - t / (n : ℝ) ^ 2 +
              (μ * γ - 2 * u + t / (n : ℝ)) ^ 2 / (15 + 4 * u + t)) +
          ((-(3 / 2) + 2 * u ^ 2 - 2 * u) / t + 4 + (8 / 3) * u - 4 * u / (n : ℝ)) *
            (fDevv / S ^ 2) +
          Rub * phiv := by
    have hts3_pos : 0 < t * S ^ 3 := mul_pos ht_pos (pow_pos hS 3)
    have hsum_t :
        0 ≤ ((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
              (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) * (t * S ^ 3) +
            (γ * (1 - μ) * t * f3v ^ 2 - (t ^ 2 / (n : ℝ) ^ 2) * f3v ^ 2 +
              t * ((μ * γ - 2 * u + t / (n : ℝ)) ^ 2 / (15 + 4 * u + t)) * f3v ^ 2) +
            ((-(3 / 2) + (4 + (8 / 3) * u - 4 * u / (n : ℝ)) * t + 2 * u ^ 2 - 2 * u) * S * fDevv) +
            (t * S ^ 3 * Rub * phiv) := by
      linarith [hcomb_C, hR_bound]
    have hid_div :
        (((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) +
          (f3v ^ 2 / S ^ 3) *
            (γ * (1 - μ) - t / (n : ℝ) ^ 2 +
              (μ * γ - 2 * u + t / (n : ℝ)) ^ 2 / (15 + 4 * u + t)) +
          ((-(3 / 2) + 2 * u ^ 2 - 2 * u) / t + 4 + (8 / 3) * u - 4 * u / (n : ℝ)) *
            (fDevv / S ^ 2) +
          Rub * phiv) * (t * S ^ 3) =
        ((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) * (t * S ^ 3) +
          (γ * (1 - μ) * t * f3v ^ 2 - (t ^ 2 / (n : ℝ) ^ 2) * f3v ^ 2 +
            t * ((μ * γ - 2 * u + t / (n : ℝ)) ^ 2 / (15 + 4 * u + t)) * f3v ^ 2) +
          ((-(3 / 2) + (4 + (8 / 3) * u - 4 * u / (n : ℝ)) * t + 2 * u ^ 2 - 2 * u) * S * fDevv) +
          (t * S ^ 3 * Rub * phiv) := by
      have hden_C0 : 15 + 4 * u + t ≠ 0 := by linarith
      clear_value γ
      field_simp [hS0, ht0, hden_C0]; ring
    rw [← hid_div] at hsum_t
    exact nonneg_of_mul_nonneg_left hsum_t hts3_pos
  have hcx_mono :
      ((-(3 / 2) + 2 * u ^ 2 - 2 * u) / t + 4 + (8 / 3) * u - 4 * u / (n : ℝ)) *
          (fDevv / S ^ 2) ≤
        ((-(3 / 2) + 2 * u ^ 2 - 2 * u) / tStar + 4 + (8 / 3) * u - 4 * u / (n : ℝ)) *
          (fDevv / S ^ 2) := by
    have hu_prod : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith only [hu1])
    have hnum_id : -(3 / 2) + 2 * u ^ 2 - 2 * u = -(3 / 2) - 2 * (u * (1 - u)) := by ring
    have hnum_neg : -(3 / 2) + 2 * u ^ 2 - 2 * u ≤ 0 := by linarith only [hu_prod, hnum_id]
    have ht_inv : 1 / tStar ≤ 1 / t := one_div_le_one_div_of_le ht_pos htStar
    have hdiv_le : (-(3 / 2) + 2 * u ^ 2 - 2 * u) / t ≤ (-(3 / 2) + 2 * u ^ 2 - 2 * u) / tStar := by
      rw [div_eq_mul_one_div (-(3 / 2) + 2 * u ^ 2 - 2 * u) t,
        div_eq_mul_one_div (-(3 / 2) + 2 * u ^ 2 - 2 * u) tStar]
      exact mul_le_mul_of_nonpos_left ht_inv hnum_neg
    have hcoef_le :
        (-(3 / 2) + 2 * u ^ 2 - 2 * u) / t + 4 + (8 / 3) * u - 4 * u / (n : ℝ) ≤
          (-(3 / 2) + 2 * u ^ 2 - 2 * u) / tStar + 4 + (8 / 3) * u - 4 * u / (n : ℝ) := by
      linarith only [hdiv_le]
    exact mul_le_mul_of_nonneg_right hcoef_le (div_nonneg hfDev_nn (sq_nonneg S))
  have hs_le1 : f3v ^ 2 / S ^ 3 ≤ 1 := (div_le_one (pow_pos hS 3)).mpr hf3_cube
  have hs_nn : 0 ≤ f3v ^ 2 / S ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hS) 3)
  have hc0s_mono :=
    c0s_monotone_in_t (n : ℝ) t tStar u μ (f3v ^ 2 / S ^ 3)
      hn4_r ht_pos htStar hu0 hu1 hμ1 hμ2 hs_nn hs_le1
  have _ := htStar_half; have _ := hRub_nn
  dsimp only [γ] at hnorm_t ⊢
  exact le_trans hnorm_t (add_le_add (add_le_add hc0s_mono hcx_mono) (le_refl (Rub * phiv)))

/-! ## Totally Symmetrized Fourth-Order Cauchy–Schwarz and Master Bochner–Simons Inequality -/

/-- Totally symmetrized basis 4-tensor
`Sym(X)_{ijkl} = (1 / 3) (X_{ijkl} + X_{ikjl} + X_{ilkj})`. -/
noncomputable def symTensorX {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (i j k l : Fin n) : ℝ :=
  (1 / 3) * (J.tensorX i j k l + J.tensorX i k j l + J.tensorX i l k j)

/-- Totally symmetrized basis 4-tensor
`Sym(Z)_{ijkl} = (1 / 3) (Z_{ijkl} + Z_{ikjl} + Z_{ilkj})`. -/
noncomputable def symTensorZ {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (i j k l : Fin n) : ℝ :=
  (1 / 3) * (J.tensorZ i j k l + J.tensorZ i k j l + J.tensorZ i l k j)

/-- Isotropic totally symmetric 4-tensor
`I_{4, ijkl} = (1 / 3) (δ_{ij} δ_{kl} + δ_{ik} δ_{jl} + δ_{il} δ_{jk})`. -/
noncomputable def tensorI4 {n : ℕ} (i j k l : Fin n) : ℝ :=
  (1 / 3) *
    (kroneckerReal i j * kroneckerReal k l +
      kroneckerReal i k * kroneckerReal j l +
      kroneckerReal i l * kroneckerReal j k)

/-- Trace-free totally symmetrized basis 4-tensor
`Sym_0(Z)_{ijkl} = Sym(Z)_{ijkl} - (2 S / (n (n + 2))) I_{4, ijkl}`. -/
noncomputable def symTensorZ0 {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S)
    (i j k l : Fin n) : ℝ :=
  J.symTensorZ i j k l - (2 * S / ((n : ℝ) * ((n : ℝ) + 2))) * tensorI4 i j k l

/-- Pairing any totally symmetric 4-tensor `T` against the 3-partition average
`(1 / 3) (F_{ijkl} + F_{ikjl} + F_{ilkj})` equals its pairing against `F`. -/
theorem sum4_symm_mul_pair_avg {n : ℕ}
    (T F : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h23 : ∀ i j k l, T i j k l = T i k j l)
    (h34 : ∀ i j k l, T i j k l = T i j l k) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        T i j k l * ((1 / 3) * (F i j k l + F i k j l + F i l k j))) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * F i j k l := by
  have ht2 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * F i k j l) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * F i j k l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
    rw [h23 i j k l]
  have ht3 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * F i l k j) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * F i j k l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * F i l k j)
          = ∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n, T i j k l * F i l k j :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ j : Fin n, ∑ k : Fin n, T i j k l * F i l k j := Finset.sum_comm
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n, T i j k l * F i l k j :=
            Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n, T i l k j * F i l k j := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun j _ => ?_
            have hsym : T i j k l = T i l k j := by
              rw [h34 i j k l, h23 i j l k, h34 i l j k]
            rw [hsym]
  have hexp :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          T i j k l * ((1 / 3) * (F i j k l + F i k j l + F i l k j))) =
        (1 / 3) *
          ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * F i j k l) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * F i k j l) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T i j k l * F i l k j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hexp, ht2, ht3]; ring

/-- Diagonal contraction of any 4-tensor `T` against `(p_i δ_{ij}) (q_k δ_{kl})`. -/
theorem sum4_mul_diag_pair {n : ℕ}
    (T : Fin n → Fin n → Fin n → Fin n → ℝ) (p q : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        T i j k l * ((p i * kroneckerReal i j) * (q k * kroneckerReal k l))) =
      ∑ i : Fin n, ∑ k : Fin n, p i * q k * T i i k k := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : ∀ j : Fin n,
      (∑ k : Fin n, ∑ l : Fin n,
          T i j k l * ((p i * kroneckerReal i j) * (q k * kroneckerReal k l))) =
        kroneckerReal i j * (∑ k : Fin n, p i * q k * T i j k k) := by
    intro j
    have hk : ∀ k : Fin n,
        (∑ l : Fin n, T i j k l * ((p i * kroneckerReal i j) * (q k * kroneckerReal k l))) =
          kroneckerReal i j * (p i * q k * T i j k k) := by
      intro k
      calc
        (∑ l : Fin n, T i j k l * ((p i * kroneckerReal i j) * (q k * kroneckerReal k l)))
            = ∑ l : Fin n, kroneckerReal k l * (kroneckerReal i j * (p i * q k * T i j k l)) := by
                refine Finset.sum_congr rfl fun l _ => by ring
        _ = kroneckerReal i j * (p i * q k * T i j k k) := sum_kroneckerReal_mul k _
    simp_rw [hk, ← Finset.mul_sum]
  simp_rw [hj, sum_kroneckerReal_mul]

/-- Total symmetry of `symTensorX` and `symTensorZ` under adjacent index swaps. -/
theorem symTensorXZ_symm_all {n : ℕ} {S : ℝ} (J : CSCMinimalHypersurfaceJet n S) :
    ((∀ i j k l : Fin n, J.symTensorZ i j k l = J.symTensorZ j i k l) ∧
      (∀ i j k l : Fin n, J.symTensorZ i j k l = J.symTensorZ i k j l) ∧
      (∀ i j k l : Fin n, J.symTensorZ i j k l = J.symTensorZ i j l k)) ∧
    ((∀ i j k l : Fin n, J.symTensorX i j k l = J.symTensorX j i k l) ∧
      (∀ i j k l : Fin n, J.symTensorX i j k l = J.symTensorX i k j l) ∧
      (∀ i j k l : Fin n, J.symTensorX i j k l = J.symTensorX i j l k)) := by
  have hvk : ∀ (v : Fin n → ℝ) (a b : Fin n),
      v a * kroneckerReal a b = v b * kroneckerReal b a := by
    intro v a b; unfold kroneckerReal
    by_cases h : a = b
    · subst h; rfl
    · have h' : b ≠ a := fun hba => h hba.symm; simp [h, h']
  have hZ12 : ∀ a b c d : Fin n, J.tensorZ b a c d = J.tensorZ a b c d := by
    intro a b c d; unfold tensorZ; rw [hvk J.lam b a]
  have hZ34 : ∀ a b c d : Fin n, J.tensorZ a b d c = J.tensorZ a b c d := by
    intro a b c d; unfold tensorZ; rw [hvk J.lam d c]
  have hZpr : ∀ a b c d : Fin n, J.tensorZ c d a b = J.tensorZ a b c d := by
    intro a b c d; unfold tensorZ; ring
  have hX12 : ∀ a b c d : Fin n, J.tensorX b a c d = J.tensorX a b c d := by
    intro a b c d; unfold tensorX; rw [hvk J.lam b a, hvk J.aVec b a]
  have hX34 : ∀ a b c d : Fin n, J.tensorX a b d c = J.tensorX a b c d := by
    intro a b c d; unfold tensorX; rw [hvk J.aVec d c, hvk J.lam d c]
  have hXpr : ∀ a b c d : Fin n, J.tensorX c d a b = J.tensorX a b c d := by
    intro a b c d; unfold tensorX; ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i j k l; unfold symTensorZ
    rw [hZ12 i j k l, ← hZpr j k i l, hZ34 i l k j, ← hZpr j l k i, hZ12 i k j l]; ring
  · intro i j k l; unfold symTensorZ; rw [hZ34 i l j k]; ring
  · intro i j k l; unfold symTensorZ; rw [hZ34 i j l k, hZ34 i l j k, hZ34 i k l j]; ring
  · intro i j k l; unfold symTensorX
    rw [hX12 i j k l, ← hXpr j k i l, hX34 i l k j, ← hXpr j l k i, hX12 i k j l]; ring
  · intro i j k l; unfold symTensorX; rw [hX34 i l j k]; ring
  · intro i j k l; unfold symTensorX; rw [hX34 i j l k, hX34 i l j k, hX34 i k l j]; ring

/-- Exact norms and inner products of `symTensorX` and `symTensorZ`. -/
theorem fourth_order_contractions_symXZ {n : ℕ} {S : ℝ}
    (J : CSCMinimalHypersurfaceJet n S) (hn : 0 < n) (hS : 0 < S) :
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorZ i j k l) ^ 2) =
      (S ^ 2 + 2 * J.f4) / 3) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        J.symTensorX i j k l * J.symTensorZ i j k l) =
      (4 / 3) * (J.fDev / S) * (J.aEff + J.f3)) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorX i j k l) ^ 2) =
      (2 * S * J.fDev + 8 * (J.fDev / S ^ 2) * (S * J.fDev + J.aEff ^ 2 + J.wJac)) / 3) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorX i j k l) ^ 2) ≤
      2 * S * J.fDev) := by
  rcases J.symTensorXZ_symm_all with ⟨⟨_, hZ23, hZ34⟩, ⟨_, hX23, hX34⟩⟩
  have hkr2 : ∀ a b : Fin n, kroneckerReal a b * kroneckerReal a b = kroneckerReal a b := by
    intro a b; unfold kroneckerReal; split_ifs <;> norm_num
  have hvk : ∀ (v : Fin n → ℝ) (a b : Fin n),
      v b * kroneckerReal b a = v a * kroneckerReal a b := by
    intro v a b; unfold kroneckerReal
    by_cases h : b = a
    · subst h; rfl
    · have h' : a ≠ b := fun hab => h hab.symm; simp [h, h']
  have hZ_diag : ∀ i k : Fin n,
      J.symTensorZ i i k k =
        (1 / 3) * (J.lam i * J.lam k + 2 * (J.lam i) ^ 2 * kroneckerReal i k) := by
    intro i k
    unfold symTensorZ tensorZ
    simp only [kroneckerReal_self, mul_one]
    rw [hvk J.lam i k]
    have hk2 := hkr2 i k
    linear_combination (2 / 3) * (J.lam i) ^ 2 * hk2
  have hX_diag : ∀ i k : Fin n,
      J.symTensorX i i k k =
        (1 / 3) * (J.lam i * J.aVec k + J.aVec i * J.lam k +
          4 * J.lam i * J.aVec i * kroneckerReal i k) := by
    intro i k
    unfold symTensorX tensorX
    simp only [kroneckerReal_self, mul_one]
    rw [hvk J.aVec i k, hvk J.lam i k]
    have hk2 := hkr2 i k
    linear_combination (4 / 3) * J.lam i * J.aVec i * hk2
  have hSZ_sq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorZ i j k l) ^ 2) =
        (S ^ 2 + 2 * J.f4) / 3 := by
    simp_rw [sq]
    change (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        J.symTensorZ i j k l * ((1 / 3) * (J.tensorZ i j k l + J.tensorZ i k j l + J.tensorZ i l k j))) = _
    rw [sum4_symm_mul_pair_avg J.symTensorZ J.tensorZ hZ23 hZ34]
    unfold tensorZ
    rw [sum4_mul_diag_pair J.symTensorZ J.lam J.lam]
    simp_rw [hZ_diag]
    have hsplit :
        (∑ i : Fin n, ∑ k : Fin n, J.lam i * J.lam k *
            ((1 / 3) * (J.lam i * J.lam k + 2 * (J.lam i) ^ 2 * kroneckerReal i k))) =
          (1 / 3) * ((∑ i : Fin n, (J.lam i) ^ 2 * (∑ k : Fin n, (J.lam k) ^ 2)) +
            2 * (∑ i : Fin n, (J.lam i) ^ 3 * (∑ k : Fin n, kroneckerReal i k * J.lam k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    simp_rw [J.norm_sq, sum_kroneckerReal_mul, ← Finset.sum_mul, J.norm_sq]
    have hf4_sum : (∑ i : Fin n, (J.lam i) ^ 3 * J.lam i) = J.f4 := by
      unfold f4; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hf4_sum]; ring
  have hSXZ :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          J.symTensorX i j k l * J.symTensorZ i j k l) =
        (4 / 3) * (J.fDev / S) * (J.aEff + J.f3) := by
    have hcomm :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            J.symTensorX i j k l * J.symTensorZ i j k l) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            J.symTensorZ i j k l *
              ((1 / 3) * (J.tensorX i j k l + J.tensorX i k j l + J.tensorX i l k j)) := by
      unfold symTensorX
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hcomm, sum4_symm_mul_pair_avg J.symTensorZ J.tensorX hZ23 hZ34]
    have hexpX :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            J.symTensorZ i j k l * J.tensorX i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.symTensorZ i j k l * ((J.lam i * kroneckerReal i j) * (J.aVec k * kroneckerReal k l))) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.symTensorZ i j k l * ((J.aVec i * kroneckerReal i j) * (J.lam k * kroneckerReal k l))) := by
      unfold tensorX
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexpX, sum4_mul_diag_pair J.symTensorZ J.lam J.aVec,
      sum4_mul_diag_pair J.symTensorZ J.aVec J.lam]
    simp_rw [hZ_diag]
    have hs1 :
        (∑ i : Fin n, ∑ k : Fin n, J.lam i * J.aVec k *
            ((1 / 3) * (J.lam i * J.lam k + 2 * (J.lam i) ^ 2 * kroneckerReal i k))) =
          (1 / 3) * ((∑ i : Fin n, (J.lam i) ^ 2 * (∑ k : Fin n, J.lam k * J.aVec k)) +
            2 * (∑ i : Fin n, (J.lam i) ^ 3 * (∑ k : Fin n, kroneckerReal i k * J.aVec k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have hs2 :
        (∑ i : Fin n, ∑ k : Fin n, J.aVec i * J.lam k *
            ((1 / 3) * (J.lam i * J.lam k + 2 * (J.lam i) ^ 2 * kroneckerReal i k))) =
          (1 / 3) * ((∑ i : Fin n, J.lam i * J.aVec i * (∑ k : Fin n, (J.lam k) ^ 2)) +
            2 * (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i * (∑ k : Fin n, kroneckerReal i k * J.lam k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hs1, hs2]
    simp_rw [J.sum_lam_mul_aVec_eq_zero hS, J.norm_sq, sum_kroneckerReal_mul, mul_zero,
      Finset.sum_const_zero, ← Finset.sum_mul, J.sum_lam_mul_aVec_eq_zero hS]
    have hcube2 :
        (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i * J.lam i) =
          ∑ i : Fin n, (J.lam i) ^ 3 * J.aVec i := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcube2, J.sum_lam_cube_aVec_eq hn hS]
    ring
  have hSX_dot :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          J.symTensorX i j k l * J.tensorX i j k l) =
        (2 * S * J.fDev + 8 * (J.fDev / S ^ 2) * (S * J.fDev + J.aEff ^ 2 + J.wJac)) / 3 := by
    have hexpX :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            J.symTensorX i j k l * J.tensorX i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.symTensorX i j k l * ((J.lam i * kroneckerReal i j) * (J.aVec k * kroneckerReal k l))) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.symTensorX i j k l * ((J.aVec i * kroneckerReal i j) * (J.lam k * kroneckerReal k l))) := by
      unfold tensorX
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexpX, sum4_mul_diag_pair J.symTensorX J.lam J.aVec,
      sum4_mul_diag_pair J.symTensorX J.aVec J.lam]
    simp_rw [hX_diag]
    have hs1 :
        (∑ i : Fin n, ∑ k : Fin n, J.lam i * J.aVec k *
            ((1 / 3) * (J.lam i * J.aVec k + J.aVec i * J.lam k +
              4 * J.lam i * J.aVec i * kroneckerReal i k))) =
          (1 / 3) * ((∑ i : Fin n, (J.lam i) ^ 2 * (∑ k : Fin n, (J.aVec k) ^ 2)) +
            (∑ i : Fin n, J.lam i * J.aVec i * (∑ k : Fin n, J.lam k * J.aVec k)) +
            4 * (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i * (∑ k : Fin n, kroneckerReal i k * J.aVec k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have hs2 :
        (∑ i : Fin n, ∑ k : Fin n, J.aVec i * J.lam k *
            ((1 / 3) * (J.lam i * J.aVec k + J.aVec i * J.lam k +
              4 * J.lam i * J.aVec i * kroneckerReal i k))) =
          (1 / 3) * ((∑ i : Fin n, J.lam i * J.aVec i * (∑ k : Fin n, J.lam k * J.aVec k)) +
            (∑ i : Fin n, (J.aVec i) ^ 2 * (∑ k : Fin n, (J.lam k) ^ 2)) +
            4 * (∑ i : Fin n, J.lam i * (J.aVec i) ^ 2 * (∑ k : Fin n, kroneckerReal i k * J.lam k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hs1, hs2]
    have hfDev_def : (∑ k : Fin n, (J.aVec k) ^ 2) = J.fDev := rfl
    simp_rw [J.sum_lam_mul_aVec_eq_zero hS, J.norm_sq, sum_kroneckerReal_mul,
      mul_zero, Finset.sum_const_zero, ← Finset.sum_mul, J.norm_sq, hfDev_def]
    have h1 : (∑ i : Fin n, (J.lam i) ^ 2 * J.aVec i * J.aVec i) =
        ∑ i : Fin n, (J.lam i) ^ 2 * (J.aVec i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ i : Fin n, J.lam i * (J.aVec i) ^ 2 * J.lam i) =
        ∑ i : Fin n, (J.lam i) ^ 2 * (J.aVec i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, J.sum_lam_sq_aVec_sq_eq hn hS]
    ring
  have hSX_sq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorX i j k l) ^ 2) =
        (2 * S * J.fDev + 8 * (J.fDev / S ^ 2) * (S * J.fDev + J.aEff ^ 2 + J.wJac)) / 3 := by
    have hrw :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorX i j k l) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            J.symTensorX i j k l *
              ((1 / 3) * (J.tensorX i j k l + J.tensorX i k j l + J.tensorX i l k j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          rw [sq]; rfl
    rw [hrw, sum4_symm_mul_pair_avg J.symTensorX J.tensorX hX23 hX34, hSX_dot]
  have hSX_le :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorX i j k l) ^ 2) ≤
        2 * S * J.fDev := by
    rcases J.fourth_order_contractions_XZY hn hS with ⟨_, hXX, _⟩
    have hdiff_nn :
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (J.tensorX i j k l - J.symTensorX i j k l) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (J.tensorX i j k l - J.symTensorX i j k l) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorX i j k l) ^ 2) -
            2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.symTensorX i j k l * J.tensorX i j k l) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorX i j k l) ^ 2) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hdot_eq_sq :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            J.symTensorX i j k l * J.tensorX i j k l) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorX i j k l) ^ 2 :=
      hSX_dot.trans hSX_sq.symm
    rw [hexp, hXX, hdot_eq_sq] at hdiff_nn
    linarith
  exact ⟨hSZ_sq, hSXZ, hSX_sq, hSX_le⟩

/-- Pairing any totally symmetric 4-tensor `T` against `tensorI4` equals its double trace
`∑_i ∑_k T_{iikk}`. -/
theorem sum4_symm_mul_tensorI4 {n : ℕ}
    (T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h23 : ∀ i j k l, T i j k l = T i k j l)
    (h34 : ∀ i j k l, T i j k l = T i j l k) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        T i j k l * tensorI4 i j k l) =
      ∑ i : Fin n, ∑ k : Fin n, T i i k k := by
  have hrw : ∀ i j k l : Fin n,
      tensorI4 i j k l =
        (1 / 3) *
          (((1 : ℝ) * kroneckerReal i j) * ((1 : ℝ) * kroneckerReal k l) +
            ((1 : ℝ) * kroneckerReal i k) * ((1 : ℝ) * kroneckerReal j l) +
            ((1 : ℝ) * kroneckerReal i l) * ((1 : ℝ) * kroneckerReal k j)) := by
    intro i j k l
    unfold tensorI4
    rw [kroneckerReal_comm j k]
    ring
  simp_rw [hrw]
  rw [sum4_symm_mul_pair_avg T
    (fun a b c d => ((1 : ℝ) * kroneckerReal a b) * ((1 : ℝ) * kroneckerReal c d)) h23 h34]
  rw [sum4_mul_diag_pair T (fun _ => 1) (fun _ => 1)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- Isotropic orthogonality of `u4, symTensorX, tensorY, tensorV b` to `tensorI4` and exact norm
of the trace-free symmetric 4-tensor `symTensorZ0`. -/
theorem fourth_order_contractions_tensorI4 {n : ℕ} {S : ℝ}
    (J : CSCMinimalHypersurfaceJet n S) (hn : 0 < n) (hS : 0 < S) (b : Fin n → ℝ) :
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (tensorI4 i j k l) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 2) / 3) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * tensorI4 i j k l) =
      (2 / 3) * S) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * tensorI4 i j k l) = 0) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * tensorI4 i j k l) = 0) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * tensorI4 i j k l) = 0) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * tensorI4 i j k l) = 0) ∧
    ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorZ0 i j k l) ^ 2) =
      S ^ 2 * ((2 - (n : ℝ) / ((n : ℝ) + 2) + 2 * (J.fDev / S ^ 2 + J.f3 ^ 2 / S ^ 3)) / 3)) := by
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos_r
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := ne_of_gt hn2_pos
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hkr2 : ∀ a c : Fin n, kroneckerReal a c * kroneckerReal a c = kroneckerReal a c := by
    intro a c; unfold kroneckerReal; split_ifs <;> norm_num
  have hI23 : ∀ i j k l : Fin n, tensorI4 i j k l = tensorI4 i k j l := by
    intro i j k l; unfold tensorI4; rw [kroneckerReal_comm j k]; ring
  have hI34 : ∀ i j k l : Fin n, tensorI4 i j k l = tensorI4 i j l k := by
    intro i j k l; unfold tensorI4
    rw [kroneckerReal_comm k l, kroneckerReal_comm j l, kroneckerReal_comm j k]; ring
  rcases J.symTensorXZ_symm_all with ⟨⟨_, hZ23, hZ34⟩, ⟨_, hX23, hX34⟩⟩
  rcases J.tensorY_symm_all with ⟨_, hY23, hY34⟩
  have hV23 : ∀ i j k l : Fin n, J.tensorV b i j k l = J.tensorV b i k j l := by
    intro i j k l; unfold tensorV
    rw [J.h3_perm_jik j k l, J.h3_perm_jki k l i, J.h3_perm_kij l i j, J.h3_perm_ikj i j k]; ring
  have hV34 : ∀ i j k l : Fin n, J.tensorV b i j k l = J.tensorV b i j l k := by
    intro i j k l; unfold tensorV
    rw [J.h3_perm_ikj j k l, J.h3_perm_jik k l i, J.h3_perm_jki l i j, J.h3_perm_kij i j k]; ring
  have hII :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (tensorI4 i j k l) ^ 2) =
        (n : ℝ) * ((n : ℝ) + 2) / 3 := by
    simp_rw [sq]
    rw [sum4_symm_mul_tensorI4 tensorI4 hI23 hI34]
    have hrow : ∀ i : Fin n, (∑ k : Fin n, tensorI4 i i k k) = ((n : ℝ) + 2) / 3 := by
      intro i
      unfold tensorI4
      have hexp :
          (∑ k : Fin n, (1 / 3) *
              (kroneckerReal i i * kroneckerReal k k +
                kroneckerReal i k * kroneckerReal i k +
                kroneckerReal i k * kroneckerReal i k)) =
            (1 / 3) * ((∑ _ : Fin n, (1 : ℝ)) + 2 * (∑ k : Fin n, kroneckerReal i k)) := by
        simp only [kroneckerReal_self, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := hkr2 i k
        linear_combination (2 / 3) * hk
      have hk1 : (∑ k : Fin n, kroneckerReal i k) = 1 := by
        simpa using sum_kroneckerReal_mul i (fun _ => (1 : ℝ))
      rw [hexp, hk1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hrow]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvk : ∀ (v : Fin n → ℝ) (a c : Fin n),
      v c * kroneckerReal c a = v a * kroneckerReal a c := by
    intro v a c; unfold kroneckerReal
    by_cases h : c = a
    · subst h; rfl
    · have h' : a ≠ c := fun hac => h hac.symm; simp [h, h']
  have hZI :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * tensorI4 i j k l) =
        (2 / 3) * S := by
    rw [sum4_symm_mul_tensorI4 J.symTensorZ hZ23 hZ34]
    have hdiag : ∀ i k : Fin n,
        J.symTensorZ i i k k =
          (1 / 3) * (J.lam i * J.lam k + 2 * (J.lam i) ^ 2 * kroneckerReal i k) := by
      intro i k; unfold symTensorZ tensorZ
      simp only [kroneckerReal_self, mul_one]
      rw [hvk J.lam i k]
      have hk := hkr2 i k
      linear_combination (2 / 3) * (J.lam i) ^ 2 * hk
    simp_rw [hdiag]
    have hsplit :
        (∑ i : Fin n, ∑ k : Fin n,
            (1 / 3) * (J.lam i * J.lam k + 2 * (J.lam i) ^ 2 * kroneckerReal i k)) =
          (1 / 3) * ((∑ i : Fin n, J.lam i * (∑ k : Fin n, J.lam k)) +
            2 * (∑ i : Fin n, (J.lam i) ^ 2 * (∑ k : Fin n, kroneckerReal i k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have hk1 : ∀ i : Fin n, (∑ k : Fin n, kroneckerReal i k) = 1 := fun i => by
      simpa using sum_kroneckerReal_mul i (fun _ => (1 : ℝ))
    rw [hsplit]
    simp_rw [J.minimal_trace, hk1, mul_zero, mul_one, Finset.sum_const_zero, J.norm_sq]
    ring
  have huI :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * tensorI4 i j k l) = 0 := by
    rw [sum4_symm_mul_tensorI4 J.u4 J.u4_symm_jk J.u4_symm_kl]
    have hdiag : ∀ i : Fin n, (∑ k : Fin n, J.u4 i i k k) = -((S - (n : ℝ)) / 2) * J.lam i := by
      intro i
      calc
        (∑ k : Fin n, J.u4 i i k k) = ∑ k : Fin n, J.u4 k k i i := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [J.u4_symm_jk i i k k, J.u4_symm_ij i k i k, J.u4_symm_kl k i i k, J.u4_symm_jk k i k i]
        _ = -((S - (n : ℝ)) / 2) * J.lam i := by
              simpa [kroneckerReal_self] using J.sum_u4_diag i i
    simp_rw [hdiag, ← Finset.mul_sum, J.minimal_trace, mul_zero]
  have hXI :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * tensorI4 i j k l) = 0 := by
    rw [sum4_symm_mul_tensorI4 J.symTensorX hX23 hX34]
    have hdiag : ∀ i k : Fin n,
        J.symTensorX i i k k =
          (1 / 3) * (J.lam i * J.aVec k + J.aVec i * J.lam k +
            4 * J.lam i * J.aVec i * kroneckerReal i k) := by
      intro i k; unfold symTensorX tensorX
      simp only [kroneckerReal_self, mul_one]
      rw [hvk J.aVec i k, hvk J.lam i k]
      have hk := hkr2 i k
      linear_combination (4 / 3) * J.lam i * J.aVec i * hk
    simp_rw [hdiag]
    have hsplit :
        (∑ i : Fin n, ∑ k : Fin n,
            (1 / 3) * (J.lam i * J.aVec k + J.aVec i * J.lam k +
              4 * J.lam i * J.aVec i * kroneckerReal i k)) =
          (1 / 3) * ((∑ i : Fin n, J.lam i * (∑ k : Fin n, J.aVec k)) +
            (∑ i : Fin n, J.aVec i * (∑ k : Fin n, J.lam k)) +
            4 * (∑ i : Fin n, J.lam i * J.aVec i * (∑ k : Fin n, kroneckerReal i k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have hk1 : ∀ i : Fin n, (∑ k : Fin n, kroneckerReal i k) = 1 := fun i => by
      simpa using sum_kroneckerReal_mul i (fun _ => (1 : ℝ))
    rw [hsplit]
    simp_rw [J.sum_aVec_eq_zero hn, J.minimal_trace, hk1, mul_zero, mul_one,
      Finset.sum_const_zero, J.sum_lam_mul_aVec_eq_zero hS]
    ring
  have hYI :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * tensorI4 i j k l) = 0 := by
    rw [sum4_symm_mul_tensorI4 J.tensorY hY23 hY34]
    have hY_diag : ∀ i : Fin n, (∑ k : Fin n, J.tensorY i i k k) = ((S * ((n : ℝ) + 4)) / 3) * J.lam i := by
      intro i
      unfold tensorY
      have hexp :
          (∑ k : Fin n, (S / 3) *
              (J.lam i * kroneckerReal i i * kroneckerReal k k +
                J.lam k * kroneckerReal k k * kroneckerReal i i +
                J.lam i * kroneckerReal i k * kroneckerReal i k +
                J.lam i * kroneckerReal i k * kroneckerReal i k +
                J.lam k * kroneckerReal k i * kroneckerReal i k +
                J.lam i * kroneckerReal i k * kroneckerReal i k)) =
            (S / 3) * ((∑ _ : Fin n, J.lam i) + (∑ k : Fin n, J.lam k) +
              3 * J.lam i * (∑ k : Fin n, kroneckerReal i k) +
              (∑ k : Fin n, kroneckerReal i k * J.lam k)) := by
        simp only [kroneckerReal_self, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hki := kroneckerReal_comm k i
        have hk := hkr2 i k
        rw [hki]
        linear_combination (S / 3) * 3 * J.lam i * hk + (S / 3) * J.lam k * hk
      have hk1 : (∑ k : Fin n, kroneckerReal i k) = 1 := by
        simpa using sum_kroneckerReal_mul i (fun _ => (1 : ℝ))
      rw [hexp, J.minimal_trace, hk1, sum_kroneckerReal_mul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hY_diag, ← Finset.mul_sum, J.minimal_trace, mul_zero]
  have hVI :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * tensorI4 i j k l) = 0 := by
    rw [sum4_symm_mul_tensorI4 (J.tensorV b) hV23 hV34]
    unfold tensorV
    have h1 : (∑ i : Fin n, ∑ k : Fin n, b i * J.h3 i k k) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum]
      have hk0 : (∑ k : Fin n, J.h3 i k k) = 0 := by
        calc
          (∑ k : Fin n, J.h3 i k k) = ∑ k : Fin n, J.h3 k k i :=
            Finset.sum_congr rfl fun k _ => J.h3_perm_jki i k k
          _ = 0 := J.minimal_covariant_first i
      rw [hk0, mul_zero]
    have h2 : (∑ i : Fin n, ∑ k : Fin n, b k * J.h3 i i k) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum, J.minimal_covariant_first k, mul_zero]
    have h3 : (∑ i : Fin n, ∑ k : Fin n, b i * J.h3 k k i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, J.minimal_covariant_first i, mul_zero]
    have h4 : (∑ i : Fin n, ∑ k : Fin n, b k * J.h3 k i i) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum]
      have hi0 : (∑ i : Fin n, J.h3 k i i) = 0 := by
        calc
          (∑ i : Fin n, J.h3 k i i) = ∑ i : Fin n, J.h3 i i k :=
            Finset.sum_congr rfl fun i _ => J.h3_perm_jki k i i
          _ = 0 := J.minimal_covariant_first k
      rw [hi0, mul_zero]
    have hexp :
        (∑ i : Fin n, ∑ k : Fin n,
            (b i * J.h3 i k k + b i * J.h3 k k i + b k * J.h3 k i i + b k * J.h3 i i k)) =
          (∑ i : Fin n, ∑ k : Fin n, b i * J.h3 i k k) +
            (∑ i : Fin n, ∑ k : Fin n, b i * J.h3 k k i) +
            (∑ i : Fin n, ∑ k : Fin n, b k * J.h3 k i i) +
            (∑ i : Fin n, ∑ k : Fin n, b k * J.h3 i i k) := by
      simp only [Finset.sum_add_distrib]
    rw [hexp, h1, h2, h3, h4]; ring
  have hZ0_sq :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorZ0 i j k l) ^ 2) =
        S ^ 2 * ((2 - (n : ℝ) / ((n : ℝ) + 2) + 2 * (J.fDev / S ^ 2 + J.f3 ^ 2 / S ^ 3)) / 3) := by
    rcases J.fourth_order_contractions_symXZ hn hS with ⟨hSZZ, _⟩
    set cI : ℝ := 2 * S / ((n : ℝ) * ((n : ℝ) + 2))
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorZ0 i j k l) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorZ i j k l) ^ 2) -
            2 * cI * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * tensorI4 i j k l) +
            cI ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (tensorI4 i j k l) ^ 2) := by
      unfold symTensorZ0
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by dsimp only [cI]; ring
    have hf4_eq : J.f4 = J.fDev + J.f3 ^ 2 / S + S ^ 2 / (n : ℝ) := by
      have hfd := J.fDev_eq hn hS; linarith only [hfd]
    rw [hexp, hSZZ, hZI, hII, hf4_eq]
    dsimp only [cI]
    generalize J.fDev = fd0, J.f3 = f30
    field_simp [hn0, hn2_ne, hS0]; ring
  exact ⟨hII, hZI, huI, hXI, hYI, hVI, hZ0_sq⟩

/-- **Totally Symmetrized Trace-Free Fourth-Order Cauchy–Schwarz Inequality**:
projects `W_sym = u4 - u Sym(X) + (vhat / t) V(b) + (3 t / (4 n)) Y` onto the trace-free totally
symmetric 4-tensor `Sym_0(Z) = Sym(Z) - (2 S / (n (n + 2))) I_4`, tightening `||Sym(Z)||² = S² dz`
to `||Sym_0(Z)||² = S² ((2 - n / (n + 2) + 2 (x + s)) / 3)` and `||Sym(X)||²` to
`min(2, 2/3 + (8/3)(fDev/S² + (aEff² + wJac)/S³)) S fDev`. -/
theorem symmetrized_fourth_order_cauchy_schwarz {n : ℕ} {S : ℝ}
    (J : CSCMinimalHypersurfaceJet n S) (hn : 0 < n) (hnS : (n : ℝ) < S) (u vhat : ℝ) :
    let t : ℝ := (S - (n : ℝ)) / S
    let sxCoeff : ℝ :=
      min 2 (2 / 3 + (8 / 3) * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3))
    let dz : ℝ := (2 - (n : ℝ) / ((n : ℝ) + 2) + 2 * (J.fDev / S ^ 2 + J.f3 ^ 2 / S ^ 3)) / 3
    0 ≤
      3 * (J.termA - 2 * J.termB) + 4 * u * J.termA -
        (3 / 2 + (4 * t / (n : ℝ)) * u - u ^ 2 * sxCoeff + 2 * u) * S * J.fDev -
        4 * u * J.f3 * (J.termC / S) +
        (((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
          (1 + 3 / (n : ℝ) + 4 * u / (n : ℝ))) * t * S ^ 3) +
        (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
        (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) *
          (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) -
        (1 / (S ^ 2 * dz)) *
          (J.termC - ((t * S / (n : ℝ)) * J.f3 -
            (4 / 3) * u * (J.fDev / S) * (J.aEff + J.f3))) ^ 2 := by
  intro t sxCoeff dz
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos_r
  have hS : 0 < S := lt_trans hn_pos_r hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have ht_pos : 0 < t := div_pos (by linarith) hS
  have ht0 : t ≠ 0 := ne_of_gt ht_pos
  have hdz_pos : 0 < dz := by
    dsimp only [dz]
    have h1 : 0 ≤ J.fDev / S ^ 2 := div_nonneg J.fDev_nonneg (sq_nonneg S)
    have h2 : 0 ≤ J.f3 ^ 2 / S ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hS) 3)
    have h3 : (n : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hS2dz_pos : 0 < S ^ 2 * dz := mul_pos (sq_pos_of_pos hS) hdz_pos
  have hS2dz_ne : S ^ 2 * dz ≠ 0 := ne_of_gt hS2dz_pos
  let b : Fin n → ℝ := fun l => J.lam l * J.vecD l / S ^ 2
  rcases J.fourth_order_contractions_XZY hn hS with ⟨_, _, _, hYY, huY, hXY, hZY⟩
  rcases J.fourth_order_contractions_u4_XZ hn hS with ⟨huZ, hXu⟩
  rcases J.fourth_order_contractions_V hS with ⟨hVY, hVZ, hXV, huV, hVV⟩
  rcases J.fourth_order_contractions_symXZ hn hS with ⟨hSZZ, hSXZ, hSXX, hSXX_le⟩
  rcases J.tensorY_symm_all with ⟨_, hY23, hY34⟩
  -- Symmetry of `tensorV b`:
  have hV23 : ∀ i j k l : Fin n, J.tensorV b i j k l = J.tensorV b i k j l := by
    intro i j k l; unfold tensorV
    rw [J.h3_perm_jik j k l, J.h3_perm_jki k l i, J.h3_perm_kij l i j, J.h3_perm_ikj i j k]; ring
  have hV34 : ∀ i j k l : Fin n, J.tensorV b i j k l = J.tensorV b i j l k := by
    intro i j k l; unfold tensorV
    rw [J.h3_perm_ikj j k l, J.h3_perm_jik k l i, J.h3_perm_jki l i j, J.h3_perm_kij i j k]; ring
  -- Pairings of `u4, Y, V(b)` with `symTensorX` and `symTensorZ` match `tensorX` and `tensorZ`:
  have huSX :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.u4 i j k l) =
        -2 * J.termA + S * J.fDev + 2 * J.f3 * J.termC / S + 2 * t * S ^ 3 / (n : ℝ) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.u4 i j k l)
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.u4 i j k l * ((1 / 3) * (J.tensorX i j k l + J.tensorX i k j l + J.tensorX i l k j)) := by
              unfold symTensorX
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorX i j k l :=
            sum4_symm_mul_pair_avg J.u4 J.tensorX J.u4_symm_jk J.u4_symm_kl
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.u4 i j k l := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = -2 * J.termA + S * J.fDev + 2 * J.f3 * J.termC / S + 2 * t * S ^ 3 / (n : ℝ) := hXu
  have huSZ :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.symTensorZ i j k l) =
        -J.termC := by
    unfold symTensorZ
    rw [sum4_symm_mul_pair_avg J.u4 J.tensorZ J.u4_symm_jk J.u4_symm_kl, huZ]
  have hSXY :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorY i j k l) =
        (8 / 3) * S * J.fDev := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorY i j k l)
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.tensorY i j k l * ((1 / 3) * (J.tensorX i j k l + J.tensorX i k j l + J.tensorX i l k j)) := by
              unfold symTensorX
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * J.tensorX i j k l :=
            sum4_symm_mul_pair_avg J.tensorY J.tensorX hY23 hY34
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorY i j k l := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = (8 / 3) * S * J.fDev := hXY
  have hSZY :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * J.tensorY i j k l) =
        (4 / 3) * S * J.f3 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * J.tensorY i j k l)
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.tensorY i j k l * ((1 / 3) * (J.tensorZ i j k l + J.tensorZ i k j l + J.tensorZ i l k j)) := by
              unfold symTensorZ
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * J.tensorZ i j k l :=
            sum4_symm_mul_pair_avg J.tensorY J.tensorZ hY23 hY34
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorZ i j k l * J.tensorY i j k l := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = (4 / 3) * S * J.f3 := hZY
  have hSXV :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorV b i j k l) =
        4 * J.termD / S ^ 2 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorV b i j k l)
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              J.tensorV b i j k l * ((1 / 3) * (J.tensorX i j k l + J.tensorX i k j l + J.tensorX i l k j)) := by
              unfold symTensorX
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorX i j k l :=
            sum4_symm_mul_pair_avg (J.tensorV b) J.tensorX hV23 hV34
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorX i j k l * J.tensorV b i j k l := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = 4 * J.termD / S ^ 2 := hXV
  have hVSZ :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.symTensorZ i j k l) = 0 := by
    unfold symTensorZ
    rw [sum4_symm_mul_pair_avg (J.tensorV b) J.tensorZ hV23 hV34, hVZ]
  let W : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l =>
    J.u4 i j k l - u * J.symTensorX i j k l + (vhat / t) * J.tensorV b i j k l +
      (3 * t / (4 * (n : ℝ))) * J.tensorY i j k l
  have hWSZ :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, W i j k l * J.symTensorZ i j k l) =
        -J.termC - (4 / 3) * u * (J.fDev / S) * (J.aEff + J.f3) + (t * S / (n : ℝ)) * J.f3 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, W i j k l * J.symTensorZ i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.symTensorZ i j k l) -
            u * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.symTensorZ i j k l) +
            (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.symTensorZ i j k l) +
            (3 * t / (4 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorZ i j k l * J.tensorY i j k l) := by
      dsimp only [W]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, huSZ, hSXZ, hVSZ, hSZY]; field_simp [hn0]; ring
  have hSXX_min :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorX i j k l) ^ 2) ≤
        sxCoeff * S * J.fDev := by
    dsimp only [sxCoeff]
    rcases le_total 2 (2 / 3 + (8 / 3) * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3)) with hle | hle
    · rw [min_eq_left hle]; linarith [hSXX_le]
    · rw [min_eq_right hle]
      have heq : (2 / 3 + (8 / 3) * (J.fDev / S ^ 2 + (J.aEff ^ 2 + J.wJac) / S ^ 3)) * S * J.fDev =
          (2 * S * J.fDev + 8 * (J.fDev / S ^ 2) * (S * J.fDev + J.aEff ^ 2 + J.wJac)) / 3 := by
        field_simp [hS0]; ring
      linarith [hSXX, heq]
  have hWW_le :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (W i j k l) ^ 2) ≤
        3 * (J.termA - 2 * J.termB) + 4 * u * J.termA -
          (3 / 2 + (4 * t / (n : ℝ)) * u - u ^ 2 * sxCoeff + 2 * u) * S * J.fDev -
          4 * u * J.f3 * (J.termC / S) +
          (((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
            (1 + 3 / (n : ℝ) + 4 * u / (n : ℝ))) * t * S ^ 3) +
          (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
          (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) *
            (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (W i j k l) ^ 2) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.u4 i j k l) ^ 2) +
            u ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorX i j k l) ^ 2) +
            (vhat / t) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorV b i j k l) ^ 2) +
            (3 * t / (4 * (n : ℝ))) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorY i j k l) ^ 2) -
            2 * u * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.u4 i j k l) +
            2 * (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorV b i j k l) +
            2 * (3 * t / (4 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorY i j k l) -
            2 * u * (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorV b i j k l) -
            2 * u * (3 * t / (4 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorY i j k l) +
            2 * (vhat / t) * (3 * t / (4 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorY i j k l) := by
      dsimp only [W]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hu4_sq := J.sum_u4_sq_eq hn hS
    dsimp only at hu4_sq
    have hu2_le :
        u ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorX i j k l) ^ 2) ≤
          u ^ 2 * (sxCoeff * S * J.fDev) :=
      mul_le_mul_of_nonneg_left hSXX_min (sq_nonneg u)
    have hid_rest :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.u4 i j k l) ^ 2) +
            u ^ 2 * (sxCoeff * S * J.fDev) +
            (vhat / t) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorV b i j k l) ^ 2) +
            (3 * t / (4 * (n : ℝ))) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.tensorY i j k l) ^ 2) -
            2 * u * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.u4 i j k l) +
            2 * (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorV b i j k l) +
            2 * (3 * t / (4 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * J.tensorY i j k l) -
            2 * u * (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorV b i j k l) -
            2 * u * (3 * t / (4 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * J.tensorY i j k l) +
            2 * (vhat / t) * (3 * t / (4 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * J.tensorY i j k l) =
          3 * (J.termA - 2 * J.termB) + 4 * u * J.termA -
            (3 / 2 + (4 * t / (n : ℝ)) * u - u ^ 2 * sxCoeff + 2 * u) * S * J.fDev -
            4 * u * J.f3 * (J.termC / S) +
            (((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
              (1 + 3 / (n : ℝ) + 4 * u / (n : ℝ))) * t * S ^ 3) +
            (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
            (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) *
              (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) := by
      rw [hu4_sq, hVV, hYY, huSX, huV, huY, hSXV, hSXY, hVY]
      dsimp only [t] at *
      generalize J.termA = tA, J.termB = tB, J.termC = tC, J.termD = tD,
        J.f3 = f30, J.fDev = fd0,
        (∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2) = hnrm0
      clear_value sxCoeff
      field_simp [hn0, hS0, ht0]; ring
    linarith only [hexp, hu2_le, hid_rest]
  rcases J.fourth_order_contractions_tensorI4 hn hS b with
    ⟨_, _, huI, hXI, hYI, hVI, hSZ0_sq⟩
  change (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (J.symTensorZ0 i j k l) ^ 2) =
    S ^ 2 * dz at hSZ0_sq
  have hWI :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, W i j k l * tensorI4 i j k l) = 0 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, W i j k l * tensorI4 i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.u4 i j k l * tensorI4 i j k l) -
            u * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.symTensorX i j k l * tensorI4 i j k l) +
            (vhat / t) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorV b i j k l * tensorI4 i j k l) +
            (3 * t / (4 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, J.tensorY i j k l * tensorI4 i j k l) := by
      dsimp only [W]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, huI, hXI, hVI, hYI]; ring
  have hWSZ0 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, W i j k l * J.symTensorZ0 i j k l) =
        -J.termC - (4 / 3) * u * (J.fDev / S) * (J.aEff + J.f3) + (t * S / (n : ℝ)) * J.f3 := by
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, W i j k l * J.symTensorZ0 i j k l) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, W i j k l * J.symTensorZ i j k l) -
            (2 * S / ((n : ℝ) * ((n : ℝ) + 2))) *
              (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, W i j k l * tensorI4 i j k l) := by
      unfold symTensorZ0
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hWSZ, hWI]; ring
  have hcs :=
    sq_sum_mul_le_sum_sq_mul_sum_sq
      (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n))
      (fun p => W p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun p => J.symTensorZ0 p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hf4_sum : ∀ (g : Fin n → Fin n → Fin n → Fin n → ℝ),
      (∑ p : Fin n × Fin n × Fin n × Fin n, g p.1 p.2.1 p.2.2.1 p.2.2.2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g i j k l := by
    intro g
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Fintype.sum_prod_type _
  rw [hf4_sum (fun i j k l => W i j k l * J.symTensorZ0 i j k l),
    hf4_sum (fun i j k l => (W i j k l) ^ 2),
    hf4_sum (fun i j k l => (J.symTensorZ0 i j k l) ^ 2),
    hWSZ0, hSZ0_sq] at hcs
  have hdiv :
      (1 / (S ^ 2 * dz)) *
          (J.termC - ((t * S / (n : ℝ)) * J.f3 -
            (4 / 3) * u * (J.fDev / S) * (J.aEff + J.f3))) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (W i j k l) ^ 2 := by
    have hneg_sq :
        (-J.termC - (4 / 3) * u * (J.fDev / S) * (J.aEff + J.f3) + (t * S / (n : ℝ)) * J.f3) ^ 2 =
          (J.termC - ((t * S / (n : ℝ)) * J.f3 -
            (4 / 3) * u * (J.fDev / S) * (J.aEff + J.f3))) ^ 2 := by ring
    rw [hneg_sq] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (div_nonneg zero_le_one (le_of_lt hS2dz_pos))
    have hr :
        (1 / (S ^ 2 * dz)) *
            ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (W i j k l) ^ 2) *
              (S ^ 2 * dz)) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (W i j k l) ^ 2 := by
      field_simp [hS2dz_ne]
    linarith
  linarith [hdiv, hWW_le]

/-- Exact algebraic difference identity for the completed-square `Q_sym(t) / t` rational form. -/
theorem q_sym_diff_identity
    (D dz B_C a1_S a0_S t tStar S3 : ℝ)
    (hD : 0 < D) (hdz : 0 < dz) (ht : 0 < t) (htStar : 0 < tStar) (hS3 : 0 < S3) :
    (dz * B_C ^ 2 + 2 * B_C * (a1_S * tStar + a0_S) - (D / tStar) * (a1_S * tStar + a0_S) ^ 2) /
        ((D * dz + tStar) * S3) -
      (dz * B_C ^ 2 + 2 * B_C * (a1_S * t + a0_S) - (D / t) * (a1_S * t + a0_S) ^ 2) /
        ((D * dz + t) * S3) =
    (tStar - t) *
      (a0_S ^ 2 / (t * tStar * dz * S3) -
        (dz * (B_C - D * a1_S) + a0_S) ^ 2 /
          (dz * (D * dz + t) * (D * dz + tStar) * S3)) := by
  field_simp
  ring

/-- Monotonicity of `c_0(t) + Q_sym(t) / (t * S³)` on `0 < t ≤ tStar` for `n ≥ 4`, `u ∈ [0, 3 / 2]`,
and `μ ∈ [1, 2]`. -/
private theorem c0Q_sym_monotone_in_t
    (nr S t tStar u μ x s f3v aSum : ℝ)
    (hn4 : 4 ≤ nr) (hS : 0 < S) (ht_pos : 0 < t) (htStar : t ≤ tStar)
    (hu0 : 0 ≤ u) (hu32 : u ≤ 3 / 2)
    (hμ1 : 1 ≤ μ) (hμ2 : μ ≤ 2)
    (hx_nn : 0 ≤ x) (hx_half : x ≤ 1 / 2)
    (hs_nn : 0 ≤ s) (hf3_sq : f3v ^ 2 = s * S ^ 3)
    (haSum_sq : aSum ^ 2 ≤ 2 * S ^ 3) :
    let γ : ℝ := 4 + (8 / 3) * u
    let D : ℝ := 15 + 4 * u
    let dz : ℝ := (2 - nr / (nr + 2) + 2 * (x + s)) / 3
    let B_C : ℝ := (γ * μ - 2 * u) * f3v
    let cs_t : ℝ := (t / nr) * f3v - (4 / 3) * u * x * aSum
    let cs_ts : ℝ := (tStar / nr) * f3v - (4 / 3) * u * x * aSum
    ((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) * t - (1 - 1 / nr + 4 * u / (3 * nr))) +
        (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) / ((D * dz + t) * S ^ 3) ≤
      ((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) * tStar - (1 - 1 / nr + 4 * u / (3 * nr))) +
        (dz * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar) * cs_ts ^ 2) / ((D * dz + tStar) * S ^ 3) := by
  intro γ D dz B_C cs_t cs_ts
  have hn_pos : 0 < nr := by linarith only [hn4]
  have hS3_pos : 0 < S ^ 3 := pow_pos hS 3
  have htStar_pos : 0 < tStar := lt_of_lt_of_le ht_pos htStar
  have hD_ge15 : (15 : ℝ) ≤ D := by dsimp only [D]; linarith only [hu0]
  have hD_pos : 0 < D := by linarith only [hD_ge15]
  have hrho_le1 : nr / (nr + 2) ≤ 1 := (div_le_one (by linarith only [hn_pos])).mpr (by linarith)
  have hdz_ge : 1 / 3 ≤ dz := by
    dsimp only [dz]
    linarith only [hrho_le1, hx_nn, hs_nn]
  have hdz_pos : 0 < dz := by linarith only [hdz_ge]
  set a1_S : ℝ := f3v / nr
  set a0_S : ℝ := -(4 / 3) * u * x * aSum
  have hcs_t_eq : cs_t = a1_S * t + a0_S := by dsimp only [cs_t, a1_S, a0_S]; ring
  have hcs_ts_eq : cs_ts = a1_S * tStar + a0_S := by dsimp only [cs_ts, a1_S, a0_S]; ring
  have hQ_diff :
      (dz * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar) * cs_ts ^ 2) / ((D * dz + tStar) * S ^ 3) -
        (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) / ((D * dz + t) * S ^ 3) =
      (tStar - t) *
        (a0_S ^ 2 / (t * tStar * dz * S ^ 3) -
          (dz * (B_C - D * a1_S) + a0_S) ^ 2 /
            (dz * (D * dz + t) * (D * dz + tStar) * S ^ 3)) := by
    rw [hcs_t_eq, hcs_ts_eq]
    exact q_sym_diff_identity D dz B_C a1_S a0_S t tStar (S ^ 3) hD_pos hdz_pos ht_pos htStar_pos hS3_pos
  -- Bound `(dz * (B_C - D * a1_S) + a0_S)² ≤ 2 * dz * (D * dz + t) * (D * dz + tStar) * S³`:
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith only [hu0]
  have hγ_mu_hi : γ * μ ≤ γ * 2 := mul_le_mul_of_nonneg_left hμ2 hγ_nn
  have hγ_mu_lo : γ * 1 ≤ γ * μ := mul_le_mul_of_nonneg_left hμ1 hγ_nn
  have hcoeff_hi : γ * μ - 2 * u - D / nr ≤ (2 / 3) * D := by
    have hDn_nn : 0 ≤ D / nr := div_nonneg (le_of_lt hD_pos) (le_of_lt hn_pos)
    dsimp only [γ, D] at hγ_mu_hi ⊢
    linarith only [hDn_nn, hγ_mu_hi, hu0, hu32]
  have hcoeff_lo : -(2 / 3) * D ≤ γ * μ - 2 * u - D / nr := by
    have hDn_le : D / nr ≤ D / 4 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
      have hm := mul_le_mul_of_nonneg_left hn4 (le_of_lt hD_pos)
      linarith only [hm]
    dsimp only [γ, D] at hDn_le hγ_mu_lo ⊢
    linarith only [hDn_le, hγ_mu_lo, hu0, hu32]
  have hcoeff_sq : (γ * μ - 2 * u - D / nr) ^ 2 ≤ (4 / 9) * D ^ 2 := by
    have hprod : 0 ≤ ((2 / 3) * D - (γ * μ - 2 * u - D / nr)) *
        ((γ * μ - 2 * u - D / nr) + (2 / 3) * D) :=
      mul_nonneg (by linarith only [hcoeff_hi]) (by linarith only [hcoeff_lo])
    have hexp : ((2 / 3) * D - (γ * μ - 2 * u - D / nr)) *
        ((γ * μ - 2 * u - D / nr) + (2 / 3) * D) =
        (4 / 9) * D ^ 2 - (γ * μ - 2 * u - D / nr) ^ 2 := by ring
    linarith only [hprod, hexp]
  have hBC_sq : (B_C - D * a1_S) ^ 2 ≤ (4 / 9) * D ^ 2 * s * S ^ 3 := by
    have hrew : B_C - D * a1_S = (γ * μ - 2 * u - D / nr) * f3v := by
      dsimp only [B_C, a1_S]; ring
    rw [hrew, mul_pow, hf3_sq]
    have hm := mul_le_mul_of_nonneg_right hcoeff_sq (mul_nonneg hs_nn (le_of_lt hS3_pos))
    linarith only [hm]
  have ha0_sq : a0_S ^ 2 ≤ (2 / 225) * D ^ 2 * S ^ 3 := by
    have hux : 0 ≤ (4 / 3) * u * x := by positivity
    have hux_ub : (4 / 3) * u * x ≤ (1 / 15) * D := by
      have hux_le : u * x ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left hx_half hu0
      dsimp only [D]
      linarith only [hux_le, hu0, hu32]
    have hux_sq : ((4 / 3) * u * x) ^ 2 ≤ (1 / 225) * D ^ 2 := by
      have hp := mul_self_le_mul_self hux hux_ub
      linarith [show ((4 / 3) * u * x) * ((4 / 3) * u * x) = ((4 / 3) * u * x) ^ 2 by ring,
        show ((1 / 15) * D) * ((1 / 15) * D) = (1 / 225) * D ^ 2 by ring, hp]
    have ha0_eq : a0_S ^ 2 = ((4 / 3) * u * x) ^ 2 * aSum ^ 2 := by
      dsimp only [a0_S]; ring
    rw [ha0_eq]
    have h1 : ((4 / 3) * u * x) ^ 2 * aSum ^ 2 ≤ ((4 / 3) * u * x) ^ 2 * (2 * S ^ 3) :=
      mul_le_mul_of_nonneg_left haSum_sq (sq_nonneg _)
    have h2 : ((4 / 3) * u * x) ^ 2 * (2 * S ^ 3) ≤ ((1 / 225) * D ^ 2) * (2 * S ^ 3) :=
      mul_le_mul_of_nonneg_right hux_sq (by positivity)
    linarith only [h1, h2]
  have hs_le_dz : s ≤ (3 / 2) * dz := by
    dsimp only [dz]
    linarith only [hrho_le1, hx_nn]
  have hdz3_lb : 1 ≤ 27 * dz ^ 3 := by
    have hdz2 : (1 / 9 : ℝ) ≤ dz ^ 2 := by
      have hp := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 3) hdz_ge
      linarith [show (1 / 3 : ℝ) * (1 / 3) = 1 / 9 by norm_num, show dz * dz = dz ^ 2 by ring, hp]
    have hm := mul_le_mul hdz_ge hdz2 (by norm_num) (le_of_lt hdz_pos)
    linarith [show (1 / 3 : ℝ) * (1 / 9) = 1 / 27 by norm_num, show dz * dz ^ 2 = dz ^ 3 by ring, hm]
  clear_value γ D dz B_C cs_t cs_ts a1_S a0_S
  have hnum_le :
      (dz * (B_C - D * a1_S) + a0_S) ^ 2 ≤ 2 * D ^ 2 * dz ^ 3 * S ^ 3 := by
    have hcau :
        (dz * (B_C - D * a1_S) + a0_S) ^ 2 ≤
          2 * dz ^ 2 * (B_C - D * a1_S) ^ 2 + 2 * a0_S ^ 2 := by
      have hsq : 0 ≤ (dz * (B_C - D * a1_S) - a0_S) ^ 2 := sq_nonneg _
      linarith only [hsq]
    have ht1 : 2 * dz ^ 2 * (B_C - D * a1_S) ^ 2 ≤ (4 / 3) * D ^ 2 * dz ^ 3 * S ^ 3 := by
      have hm1 := mul_le_mul_of_nonneg_left hBC_sq (by positivity : 0 ≤ 2 * dz ^ 2)
      have hm2 : (8 / 9) * D ^ 2 * dz ^ 2 * S ^ 3 * s ≤
          (8 / 9) * D ^ 2 * dz ^ 2 * S ^ 3 * ((3 / 2) * dz) :=
        mul_le_mul_of_nonneg_left hs_le_dz (by positivity)
      linarith only [hm1, hm2]
    have ht2 : 2 * a0_S ^ 2 ≤ (108 / 225) * D ^ 2 * dz ^ 3 * S ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left hdz3_lb (by positivity : 0 ≤ (4 / 225) * D ^ 2 * S ^ 3)
      linarith only [ha0_sq, hm]
    have h408 : (4 / 3 + 108 / 225 : ℝ) * (D ^ 2 * dz ^ 3 * S ^ 3) ≤
        2 * (D ^ 2 * dz ^ 3 * S ^ 3) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hcau, ht1, ht2, h408]
  have hden_ge : D ^ 2 * dz ^ 2 ≤ (D * dz + t) * (D * dz + tStar) := by
    have hexp : (D * dz + t) * (D * dz + tStar) - D ^ 2 * dz ^ 2 =
        D * dz * (t + tStar) + t * tStar := by ring
    have h1 : 0 ≤ D * dz * (t + tStar) :=
      mul_nonneg (mul_nonneg (le_of_lt hD_pos) (le_of_lt hdz_pos)) (by linarith only [ht_pos, htStar_pos])
    have h2 : 0 ≤ t * tStar := mul_nonneg (le_of_lt ht_pos) (le_of_lt htStar_pos)
    linarith only [hexp, h1, h2]
  have hnum_den :
      (dz * (B_C - D * a1_S) + a0_S) ^ 2 ≤
        2 * (dz * (D * dz + t) * (D * dz + tStar) * S ^ 3) := by
    have hm := mul_le_mul_of_nonneg_left hden_ge (by positivity : 0 ≤ 2 * dz * S ^ 3)
    linarith only [hnum_le, hm]
  have hrat_le2 :
      (dz * (B_C - D * a1_S) + a0_S) ^ 2 /
          (dz * (D * dz + t) * (D * dz + tStar) * S ^ 3) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hnum_den]
  have ha0_term_nn : 0 ≤ a0_S ^ 2 / (t * tStar * dz * S ^ 3) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hc0_slope : (2 : ℝ) ≤ 2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2) := by
    have h1 : 0 ≤ 3 / (8 * nr) := div_nonneg (by norm_num) (by linarith only [hn_pos])
    have h2 : 0 ≤ 3 / (2 * nr ^ 2) := div_nonneg (by norm_num) (by positivity)
    linarith only [h1, h2]
  have htot_diff :
      (((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) * tStar - (1 - 1 / nr + 4 * u / (3 * nr))) +
        (dz * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar) * cs_ts ^ 2) / ((D * dz + tStar) * S ^ 3)) -
      (((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) * t - (1 - 1 / nr + 4 * u / (3 * nr))) +
        (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) / ((D * dz + t) * S ^ 3)) =
      (tStar - t) *
        ((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) +
          a0_S ^ 2 / (t * tStar * dz * S ^ 3) -
          (dz * (B_C - D * a1_S) + a0_S) ^ 2 /
            (dz * (D * dz + t) * (D * dz + tStar) * S ^ 3)) := by
    linear_combination hQ_diff
  have hfac_nn :
      0 ≤ (tStar - t) *
        ((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) +
          a0_S ^ 2 / (t * tStar * dz * S ^ 3) -
          (dz * (B_C - D * a1_S) + a0_S) ^ 2 /
            (dz * (D * dz + t) * (D * dz + tStar) * S ^ 3)) :=
    mul_nonneg (by linarith only [htStar]) (by linarith only [hc0_slope, ha0_term_nn, hrat_le2])
  linarith only [htot_diff, hfac_nn]

/-- Auxiliary bounds `J.fDev / S² ≤ 1 / 2` and `(J.aEff + J.f₃)² ≤ 2 S³` for `n ≥ 4`, `S > 0`. -/
theorem jet_x_and_aSum_bounds {n : ℕ} {S : ℝ}
    (J : CSCMinimalHypersurfaceJet n S) (hn : 4 ≤ n) (hS : 0 < S) :
    J.fDev / S ^ 2 ≤ 1 / 2 ∧ (J.aEff + J.f3) ^ 2 ≤ 2 * S ^ 3 := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by linarith only [hn4_r]
  have hjac := J.jacobi_uJac_wJac_bound hn hS
  have hfDev_nn : 0 ≤ J.fDev := J.fDev_nonneg
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn4_r]
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := ne_of_gt hn2_pos
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith only [hn4_r]
  have hx_half : J.fDev / S ^ 2 ≤ 1 / 2 := by
    have h1 : 0 ≤ (((n : ℝ) - 2) / ((n : ℝ) - 3)) * J.uJac ^ 2 :=
      mul_nonneg (div_nonneg (le_of_lt hn2_pos) (le_of_lt hn3_pos)) (sq_nonneg _)
    have h2 : 0 ≤ 2 * J.wJac := mul_nonneg zero_le_two J.wJac_nonneg
    have h3 : 0 ≤ (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2 :=
      mul_nonneg (div_nonneg (by linarith only [hn4_r]) (le_of_lt hn2_pos)) (sq_nonneg _)
    have h4 : 0 ≤ (2 / (n : ℝ)) * S ^ 3 :=
      mul_nonneg (div_nonneg zero_le_two (le_of_lt hn_pos_r)) (pow_nonneg (le_of_lt hS) 3)
    have h2f : 2 * S * J.fDev ≤ S ^ 3 := by linarith only [hjac, h1, h2, h3, h4]
    rw [div_le_iff₀ (sq_pos_of_pos hS)]
    have hmul : 2 * S * J.fDev ≤ 2 * S * ((1 / 2) * S ^ 2) := by
      have hrw : 2 * S * ((1 / 2) * S ^ 2) = S ^ 3 := by ring
      linarith only [h2f, hrw]
    exact le_of_mul_le_mul_left hmul (by linarith only [hS])
  have haSum_sq : (J.aEff + J.f3) ^ 2 ≤ 2 * S ^ 3 := by
    have hα_ge1 : (1 : ℝ) ≤ ((n : ℝ) - 2) / ((n : ℝ) - 3) := by
      rw [one_le_div hn3_pos]; linarith only [hn4_r]
    have hc_s_ge1 : (1 : ℝ) ≤ ((n : ℝ) - 1) / ((n : ℝ) - 2) := by
      rw [one_le_div hn2_pos]; linarith only [hn4_r]
    have hu_sq_le : J.uJac ^ 2 + J.f3 ^ 2 ≤ S ^ 3 := by
      have hm1 : 1 * J.uJac ^ 2 ≤ (((n : ℝ) - 2) / ((n : ℝ) - 3)) * J.uJac ^ 2 :=
        mul_le_mul_of_nonneg_right hα_ge1 (sq_nonneg _)
      have hm2 : 1 * J.f3 ^ 2 ≤ (((n : ℝ) - 1) / ((n : ℝ) - 2)) * J.f3 ^ 2 :=
        mul_le_mul_of_nonneg_right hc_s_ge1 (sq_nonneg _)
      have hw : 0 ≤ 2 * J.wJac := mul_nonneg zero_le_two J.wJac_nonneg
      have hf : 0 ≤ 2 * S * J.fDev := mul_nonneg (by linarith only [hS]) hfDev_nn
      have h2n : 0 ≤ (2 / (n : ℝ)) * S ^ 3 :=
        mul_nonneg (div_nonneg zero_le_two (le_of_lt hn_pos_r)) (pow_nonneg (le_of_lt hS) 3)
      linarith only [hjac, hm1, hm2, hw, hf, h2n]
    have ha_rw : J.aEff + J.f3 = J.uJac + (((n : ℝ) - 3) / ((n : ℝ) - 2)) * J.f3 := by
      have halg : ∀ u0 f0 d0 : ℝ, d0 ≠ 0 → (u0 - f0 / d0) + f0 = u0 + ((d0 - 1) / d0) * f0 := by
        intro u0 f0 d0 hd0; field_simp [hd0]; ring
      have h1 := halg J.uJac J.f3 ((n : ℝ) - 2) hn2_ne
      have hd_sub : ((n : ℝ) - 2) - 1 = (n : ℝ) - 3 := by ring
      rw [hd_sub] at h1
      exact h1
    rw [ha_rw]
    set κ : ℝ := ((n : ℝ) - 3) / ((n : ℝ) - 2)
    have hκ0 : 0 ≤ κ := div_nonneg (le_of_lt hn3_pos) (le_of_lt hn2_pos)
    have hκ1 : κ ≤ 1 := (div_le_one hn2_pos).mpr (by linarith only [hn4_r])
    have hκ_sq : κ ^ 2 * J.f3 ^ 2 ≤ 1 * J.f3 ^ 2 := by
      have hp := mul_self_le_mul_self hκ0 hκ1
      have hsq1 : κ ^ 2 ≤ 1 := by linarith [show κ * κ = κ ^ 2 by ring, hp]
      exact mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
    have hcau : (J.uJac + κ * J.f3) ^ 2 ≤ 2 * J.uJac ^ 2 + 2 * (κ ^ 2 * J.f3 ^ 2) := by
      have hsq : 0 ≤ (J.uJac - κ * J.f3) ^ 2 := sq_nonneg _
      linarith
    linarith only [hcau, hκ_sq, hu_sq_le]
  exact ⟨hx_half, haSum_sq⟩

private theorem sym_complete_square_C_identity
    (u f3v tC S cs_t dz γ μ M_AB D B_C t : ℝ)
    (hS : 0 < S) (ht : 0 < t) (hdz : 0 < dz) (hM : 0 < M_AB)
    (hD : D = 3 * M_AB) (hBC : B_C = (γ * μ - 2 * u) * f3v) :
    -(4 * u * f3v * (tC / S)) -
      (tC / S - cs_t) ^ 2 / dz +
      (γ / S) * (μ * (2 * f3v * tC)) -
      M_AB * ((3 * tC ^ 2) / (t * S ^ 2)) +
      ((D * dz + t) / (t * dz)) *
        (tC / S - (t * (dz * B_C + cs_t)) / (D * dz + t)) ^ 2 =
    (t / (D * dz + t)) * (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) := by
  subst hD hBC
  field_simp
  ring

private theorem sym_base_algebraic_identity
    (nr S t u sxCoeff γ M_AB μ ν tA tB f3v fDevv sD JD : ℝ)
    (hn0 : nr ≠ 0) (hS0 : S ≠ 0) (hγ : γ = 4 + (8 / 3) * u) (hM : M_AB = 5 + (4 / 3) * u) :
    (3 * (tA - 2 * tB) + 4 * u * tA -
        (3 / 2 + (4 * t / nr) * u - u ^ 2 * sxCoeff + 2 * u) * S * fDevv +
        (((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) * t -
          (1 + 3 / nr + 4 * u / nr)) * t * S ^ 3)) +
      (-(γ / S) *
        (-(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / nr) +
          S * (2 * tA + tB) -
          μ * (-(t * S) * f3v ^ 2) - 3 * ν * sD)) +
      M_AB * (tA + 2 * tB - 4 * JD) =
    ((-(3 / 2 + 2 * u) + (γ - 4 * u / nr) * t + u ^ 2 * sxCoeff) * S * fDevv) +
      (((2 + 3 / (8 * nr) + 3 / (2 * nr ^ 2)) * t -
        (1 - 1 / nr + 4 * u / (3 * nr))) * t * S ^ 3) +
      γ * (1 - μ) * t * f3v ^ 2 +
      (3 * ν * γ * (sD / S) - 4 * M_AB * JD) := by
  subst hγ hM
  field_simp [hn0, hS0]
  ring

private theorem q_mul_s3_helper (q d s3 t0 : ℝ) (hd : d ≠ 0) (hs3 : s3 ≠ 0) :
    (q / (d * s3)) * (t0 * s3) = (t0 / d) * q := by
  field_simp [hd, hs3]

private theorem x_mul_ts3_helper (k m x0 t0 s0 : ℝ) (ht0 : t0 ≠ 0) :
    ((k / t0 + m) * x0) * (t0 * s0 ^ 3) = (k + m * t0) * s0 * (x0 * s0 ^ 2) := by
  field_simp [ht0]

/-- **Master Symmetrized Quartic-Potential Bochner–Simons Inequality**:
upgrades `master_quartic_bochner_simons_bound` to the totally symmetrized 4-tensor space
`Sym(X), Sym(Z)` with parameter range `u ∈ [0, 3 / 2]` and full `t`-monotonicity on `(0, tStar]`,
powering the all-dimension `S > (21 / 13) n` and low-dimension `S > (5 / 3) n` pinching bounds. -/
theorem master_symmetrized_quartic_bochner_simons_bound {n : ℕ} {S : ℝ}
    (J : CSCMinimalHypersurfaceJet n S)
    (hn : 4 ≤ n) (hnS : (n : ℝ) < S)
    (tStar μ ν u vhat khat z0 wD Rub : ℝ)
    (htStar : (S - (n : ℝ)) / S ≤ tStar) (htStar_half : tStar ≤ 1 / 2)
    (hu0 : 0 ≤ u) (hu32 : u ≤ 3 / 2)
    (hμ1 : 1 ≤ μ) (hμ2 : μ ≤ 2)
    (hk0 : 0 ≤ khat) (hk1 : khat ≤ 1)
    (hz0_lo : 0 ≤ z0) (hz0_hi : z0 ≤ 1 / 2)
    (hv_pos : 0 < vhat)
    (hv_hi : vhat ≤ (3 + 2 * u) * ((n : ℝ) + 2) / (4 * (n : ℝ) + 2))
    (hwD_nn : 0 ≤ wD)
    (hwD_hi : 3 * ν * (4 + (8 / 3) * u) - 4 * (5 + (4 / 3) * u) * (2 * khat - khat ^ 2) ≤ wD)
    (hRub_nn : 0 ≤ Rub)
    (hRub_z0 :
      let ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
      let P0 : ℝ := ρ * wD
      let Q2 : ℝ := 24 * vhat ^ 2 * ρ / tStar
      P0 + Q2 * z0 ^ 2 ≤ Rub)
    (hRub_z1 :
      let ρ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
      let M_AB : ℝ := 5 + (4 / 3) * u
      let P0 : ℝ := ρ * wD
      let L1 : ℝ :=
        ρ * (8 * M_AB * khat ^ 2 - 2 * wD) +
          (1 / tStar) * (4 * vhat ^ 2 * (1 + 3 * ρ) - 4 * (3 + 2 * u) * vhat)
      let Q2 : ℝ := 24 * vhat ^ 2 * ρ / tStar
      (P0 + Q2 * z0 ^ 2) + (1 / 2) * (L1 - 2 * Q2 * z0) ≤ Rub)
    (hGrad : ∀ k : Fin n, ∑ i : Fin n, J.qMuVec μ i * J.h3 i i k = 0)
    (hLap :
      -(S - (n : ℝ)) * S * J.f4 + S * (2 * J.termA + J.termB) -
        μ * (-(S - (n : ℝ)) * J.f3 ^ 2 + 2 * J.f3 * J.termC) - 3 * ν * J.sumDSq ≤ 0) :
    let x : ℝ := J.fDev / S ^ 2
    let s : ℝ := J.f3 ^ 2 / S ^ 3
    let γ : ℝ := 4 + (8 / 3) * u
    let D : ℝ := 15 + 4 * u
    let dz : ℝ := (2 - (n : ℝ) / ((n : ℝ) + 2) + 2 * (x + s)) / 3
    let sxCoeff : ℝ := min 2 (2 / 3 + (8 / 3) * (x + (J.aEff ^ 2 + J.wJac) / S ^ 3))
    let B_C : ℝ := (γ * μ - 2 * u) * J.f3
    let cs_ts : ℝ := (tStar / (n : ℝ)) * J.f3 - (4 / 3) * u * x * (J.aEff + J.f3)
    0 ≤
      ((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * tStar -
          (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) +
        γ * (1 - μ) * s +
        (dz * B_C ^ 2 + 2 * B_C * cs_ts - (D / tStar) * cs_ts ^ 2) /
          ((D * dz + tStar) * S ^ 3) +
        ((-(3 / 2 + 2 * u) + u ^ 2 * sxCoeff) / tStar + γ - 4 * u / (n : ℝ)) * x +
        Rub * J.phiStarMuSq μ := by
  intro x s γ D dz sxCoeff B_C cs_ts
  have hn_pos : 0 < n := by omega
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by linarith
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos_r
  have hS : 0 < S := lt_trans hn_pos_r hnS
  have hS0 : S ≠ 0 := ne_of_gt hS
  have _ := hk0; have _ := hk1; have _ := hz0_lo; have _ := hz0_hi
  have _ := htStar_half; have _ := hRub_nn
  have h32 := J.symmetrized_fourth_order_cauchy_schwarz hn_pos hnS u vhat
  dsimp only at h32
  have h22 := J.cubic_trace_cauchy_schwarz_bound hn_pos hS
  have hjac := J.jacobi_uJac_wJac_bound hn hS
  set t : ℝ := (S - (n : ℝ)) / S
  set JD : ℝ := ∑ l : Fin n, (J.vecD l) ^ 2 / (S + (2 * (n : ℝ) / ((n : ℝ) + 2)) * (J.lam l) ^ 2)
  set Hnorm : ℝ := ∑ i : Fin n, ∑ j : Fin n, (J.matB (fun k => J.lam k * J.vecD k) i j) ^ 2
  have ht_pos : 0 < t := div_pos (by linarith) hS
  have ht0 : t ≠ 0 := ne_of_gt ht_pos
  have htStar_pos : 0 < tStar := lt_of_lt_of_le ht_pos htStar
  have htS_eq : S - (n : ℝ) = t * S := by dsimp only [t]; field_simp [hS0]
  have hSn_eq : S * (S - (n : ℝ)) = t * S ^ 2 := by rw [htS_eq]; ring
  set M_AB : ℝ := 5 + (4 / 3) * u
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hM_pos : 0 < M_AB := by dsimp only [M_AB]; linarith
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have hR_bound :
      (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (J.termD / (t * S ^ 2)) +
          3 * ν * γ * (J.sumDSq / S) +
          (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) * Hnorm -
          4 * M_AB * JD ≤
        t * S ^ 3 * Rub * J.phiStarMuSq μ :=
    J.fourth_order_residual_tangent_bound hn hnS tStar μ ν u vhat khat z0 wD Rub
      htStar hv_pos hv_hi hwD_nn hwD_hi hu0 hRub_z0 hRub_z1 hGrad
  have hf4_eq : J.f4 = J.fDev + J.f3 ^ 2 / S + S ^ 2 / (n : ℝ) := by
    have hfd := J.fDev_eq hn_pos hS; linarith
  have hfDev_nn : 0 ≤ J.fDev := J.fDev_nonneg
  have hx_nn : 0 ≤ x := div_nonneg hfDev_nn (sq_nonneg S)
  have hs_nn : 0 ≤ s := div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hS) 3)
  have hdz_pos : 0 < dz := by
    dsimp only [dz]
    have h1 : (n : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith only [h1, hx_nn, hs_nn]
  have hdz0 : dz ≠ 0 := ne_of_gt hdz_pos
  rcases J.jet_x_and_aSum_bounds hn hS with ⟨hx_half, haSum_sq⟩
  change x ≤ 1 / 2 at hx_half
  rw [hSn_eq] at h22
  have hLap' := hLap
  rw [hf4_eq, htS_eq] at hLap'
  set f3v : ℝ := J.f3
  set fDevv : ℝ := J.fDev
  set phiv : ℝ := J.phiStarMuSq μ
  set aSum : ℝ := J.aEff + J.f3
  set tA : ℝ := J.termA
  set tB : ℝ := J.termB
  set tC : ℝ := J.termC
  set tD : ℝ := J.termD
  set sD : ℝ := J.sumDSq
  have hf3_sq_eq : f3v ^ 2 = s * S ^ 3 := by
    dsimp only [f3v, s]; field_simp [hS0]
  have hfDev_eq_x : fDevv = x * S ^ 2 := by
    dsimp only [fDevv, x]; field_simp [hS0]
  change 0 ≤ 3 * (tA - 2 * tB) + 4 * u * tA -
      (3 / 2 + (4 * t / (n : ℝ)) * u - u ^ 2 * sxCoeff + 2 * u) * S * fDevv -
      4 * u * f3v * (tC / S) +
      (((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
        (1 + 3 / (n : ℝ) + 4 * u / (n : ℝ))) * t * S ^ 3) +
      (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (tD / (t * S ^ 2)) +
      (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) * Hnorm -
      (1 / (S ^ 2 * dz)) *
        (tC - ((t * S / (n : ℝ)) * f3v - (4 / 3) * u * (fDevv / S) * aSum)) ^ 2 at h32
  change -(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / (n : ℝ)) + S * (2 * tA + tB) -
      μ * (-(t * S) * f3v ^ 2 + 2 * f3v * tC) - 3 * ν * sD ≤ 0 at hLap'
  change 3 * tC ^ 2 ≤ (tA + 2 * tB - 4 * JD) * (t * S ^ 2) at h22
  change (4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (tD / (t * S ^ 2)) +
      3 * ν * γ * (sD / S) + (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) * Hnorm -
      4 * M_AB * JD ≤ t * S ^ 3 * Rub * phiv at hR_bound
  have hsx_le2 : sxCoeff ≤ 2 := min_le_left _ _
  have hBC_def : B_C = (γ * μ - 2 * u) * f3v := rfl
  have hdz_eq : (2 - (n : ℝ) / ((n : ℝ) + 2) + 2 * (x + s)) / 3 = dz := rfl
  have hD_eq : 15 + 4 * u = D := rfl
  have hγ_eq : 4 + (8 / 3) * u = γ := rfl
  have hM_eq : M_AB = 5 + (4 / 3) * u := rfl
  have hD3M : D = 3 * M_AB := by dsimp only [D, M_AB]; ring
  have hcs_ts_eq : (tStar / (n : ℝ)) * f3v - (4 / 3) * u * x * aSum = cs_ts := rfl
  clear_value t JD Hnorm f3v fDevv phiv aSum tA tB tC tD sD sxCoeff x s dz B_C cs_ts γ D M_AB
  have hLap_scaled :
      0 ≤ -(γ / S) *
        (-(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / (n : ℝ)) +
          S * (2 * tA + tB) -
          μ * (-(t * S) * f3v ^ 2 + 2 * f3v * tC) - 3 * ν * sD) := by
    have hdiv_nn : 0 ≤ γ / S := div_nonneg (le_of_lt hγ_pos) (le_of_lt hS)
    have hnp := mul_nonpos_of_nonneg_of_nonpos hdiv_nn hLap'
    simpa only [neg_mul] using neg_nonneg.mpr hnp
  have hAB_lb :
      (3 * tC ^ 2) / (t * S ^ 2) + 4 * JD ≤ tA + 2 * tB := by
    have hts2 : 0 < t * S ^ 2 := mul_pos ht_pos (sq_pos_of_pos hS)
    have hdiv := (div_le_iff₀ hts2).mpr h22
    linarith only [hdiv]
  set cs_t : ℝ := (t / (n : ℝ)) * f3v - (4 / 3) * u * x * aSum
  have hDt_pos : 0 < D * dz + t := add_pos (mul_pos hD_pos hdz_pos) ht_pos
  have hDt0 : D * dz + t ≠ 0 := ne_of_gt hDt_pos
  -- Step 2: Complete the square over `chat = tC / S`!
  have hcomb_C :
      0 ≤
        ((-(3 / 2 + 2 * u) + (γ - 4 * u / (n : ℝ)) * t + u ^ 2 * sxCoeff) * S * fDevv) +
          (((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) * t * S ^ 3) +
          (γ * (1 - μ) * t * f3v ^ 2 +
            (t / (D * dz + t)) * (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2)) +
          ((4 * vhat ^ 2 - (12 + 8 * u) * vhat) * (tD / (t * S ^ 2)) +
            3 * ν * γ * (sD / S) +
            (12 * vhat ^ 2 / (t ^ 2 * S ^ 4)) * Hnorm -
            4 * M_AB * JD) := by
    have hsq_C :
        0 ≤ ((D * dz + t) / (t * dz)) *
          (tC / S - (t * (dz * B_C + cs_t)) / (D * dz + t)) ^ 2 :=
      mul_nonneg (div_nonneg (le_of_lt hDt_pos) (le_of_lt (mul_pos ht_pos hdz_pos))) (sq_nonneg _)
    have hAB_diff :
        0 ≤ M_AB * (tA + 2 * tB - ((3 * tC ^ 2) / (t * S ^ 2) + 4 * JD)) :=
      mul_nonneg (le_of_lt hM_pos) (by linarith only [hAB_lb])
    have hcs_rew :
        (1 / (S ^ 2 * dz)) *
            (tC - ((t * S / (n : ℝ)) * f3v - (4 / 3) * u * (fDevv / S) * aSum)) ^ 2 =
          (tC / S - cs_t) ^ 2 / dz := by
      dsimp only [cs_t]
      rw [hfDev_eq_x]
      field_simp [hn0, hS0, hdz0]
    have hid_C :=
      sym_complete_square_C_identity u f3v tC S cs_t dz γ μ M_AB D B_C t
        hS ht_pos hdz_pos hM_pos hD3M hBC_def
    have hid_base :=
      sym_base_algebraic_identity (n : ℝ) S t u sxCoeff γ M_AB μ ν tA tB f3v fDevv sD JD
        hn0 hS0 hγ_eq.symm hM_eq
    have hid_split :
        (-(γ / S) *
          (-(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / (n : ℝ)) +
            S * (2 * tA + tB) -
            μ * (-(t * S) * f3v ^ 2 + 2 * f3v * tC) - 3 * ν * sD)) +
        M_AB * (tA + 2 * tB - ((3 * tC ^ 2) / (t * S ^ 2) + 4 * JD)) =
        (-(γ / S) *
          (-(t * S) * S * (fDevv + f3v ^ 2 / S + S ^ 2 / (n : ℝ)) +
            S * (2 * tA + tB) -
            μ * (-(t * S) * f3v ^ 2) - 3 * ν * sD)) +
        (γ / S) * (μ * (2 * f3v * tC)) +
        M_AB * (tA + 2 * tB - 4 * JD) -
        M_AB * ((3 * tC ^ 2) / (t * S ^ 2)) := by
      ring
    rw [hcs_rew] at h32
    linarith only [h32, hLap_scaled, hAB_diff, hsq_C, hid_split, hid_C, hid_base]
  -- Step 3: Divide by `t * S³ > 0`!
  have hnorm_t :
      0 ≤
        ((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) +
          γ * (1 - μ) * s +
          (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) / ((D * dz + t) * S ^ 3) +
          ((-(3 / 2 + 2 * u) + u ^ 2 * sxCoeff) / t + γ - 4 * u / (n : ℝ)) * x +
          Rub * phiv := by
    have hts3_pos : 0 < t * S ^ 3 := mul_pos ht_pos (pow_pos hS 3)
    have hsum_t :
        0 ≤ ((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
              (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) * (t * S ^ 3) +
            (γ * (1 - μ) * t * f3v ^ 2 +
              (t / (D * dz + t)) * (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2)) +
            ((-(3 / 2 + 2 * u) + (γ - 4 * u / (n : ℝ)) * t + u ^ 2 * sxCoeff) * S * fDevv) +
            (t * S ^ 3 * Rub * phiv) := by
      linarith only [hcomb_C, hR_bound]
    have hid_div :
        (((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) +
          γ * (1 - μ) * s +
          (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) / ((D * dz + t) * S ^ 3) +
          ((-(3 / 2 + 2 * u) + u ^ 2 * sxCoeff) / t + γ - 4 * u / (n : ℝ)) * x +
          Rub * phiv) * (t * S ^ 3) =
        ((2 + 3 / (8 * (n : ℝ)) + 3 / (2 * (n : ℝ) ^ 2)) * t -
            (1 - 1 / (n : ℝ) + 4 * u / (3 * (n : ℝ)))) * (t * S ^ 3) +
          (γ * (1 - μ) * t * f3v ^ 2 +
            (t / (D * dz + t)) * (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2)) +
          ((-(3 / 2 + 2 * u) + (γ - 4 * u / (n : ℝ)) * t + u ^ 2 * sxCoeff) * S * fDevv) +
          (t * S ^ 3 * Rub * phiv) := by
      have hS3_ne : S ^ 3 ≠ 0 := pow_ne_zero 3 hS0
      have h1 := q_mul_s3_helper (dz * B_C ^ 2 + 2 * B_C * cs_t - (D / t) * cs_t ^ 2) (D * dz + t) (S ^ 3) t hDt0 hS3_ne
      have h2 := x_mul_ts3_helper (-(3 / 2 + 2 * u) + u ^ 2 * sxCoeff) (γ - 4 * u / (n : ℝ)) x t S ht0
      rw [hf3_sq_eq, hfDev_eq_x]
      linear_combination h1 + h2
    rw [← hid_div] at hsum_t
    exact nonneg_of_mul_nonneg_left hsum_t hts3_pos
  -- Step 4: Apply `t`-monotonicity on `(0, tStar]`!
  have hcx_mono :
      ((-(3 / 2 + 2 * u) + u ^ 2 * sxCoeff) / t + γ - 4 * u / (n : ℝ)) * x ≤
        ((-(3 / 2 + 2 * u) + u ^ 2 * sxCoeff) / tStar + γ - 4 * u / (n : ℝ)) * x := by
    have hu2_sx : u ^ 2 * sxCoeff ≤ 2 * u ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsx_le2 (sq_nonneg u)
      linarith only [hm]
    have hnum_neg : -(3 / 2 + 2 * u) + u ^ 2 * sxCoeff ≤ 0 := by
      have hfac : -(3 / 2 + 2 * u) + 2 * u ^ 2 = -2 * (u + 1 / 2) * (3 / 2 - u) := by ring
      have hp : 0 ≤ 2 * (u + 1 / 2) * (3 / 2 - u) :=
        mul_nonneg (by linarith only [hu0]) (by linarith only [hu32])
      linarith only [hu2_sx, hfac, hp]
    have ht_inv : 1 / tStar ≤ 1 / t := one_div_le_one_div_of_le ht_pos htStar
    have hdiv_le :
        (-(3 / 2 + 2 * u) + u ^ 2 * sxCoeff) / t ≤
          (-(3 / 2 + 2 * u) + u ^ 2 * sxCoeff) / tStar := by
      rw [div_eq_mul_one_div _ t, div_eq_mul_one_div _ tStar]
      exact mul_le_mul_of_nonpos_left ht_inv hnum_neg
    exact mul_le_mul_of_nonneg_right (by linarith only [hdiv_le]) hx_nn
  have hc0Q_mono :=
    c0Q_sym_monotone_in_t (n : ℝ) S t tStar u μ x s f3v aSum
      hn4_r hS ht_pos htStar hu0 hu32 hμ1 hμ2 hx_nn hx_half hs_nn hf3_sq_eq haSum_sq
  have hcs_t_eq : (t / (n : ℝ)) * f3v - (4 / 3) * u * x * aSum = cs_t := rfl
  dsimp only at hc0Q_mono
  rw [hγ_eq, hD_eq, hdz_eq, ← hBC_def, hcs_t_eq, hcs_ts_eq] at hc0Q_mono
  linarith only [hnorm_t, hcx_mono, hc0Q_mono]

end CSCMinimalHypersurfaceJet

end TruthMines.ChernMinimalHypersurfaceSecondGap

