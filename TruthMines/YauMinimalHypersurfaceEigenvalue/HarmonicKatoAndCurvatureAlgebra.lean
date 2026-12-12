import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Harmonic Jet Kato Inequalities and Minimal Hypersurface Curvature Algebra

Develops the pure-kernel algebraic and tensor-analytic foundations for quantitative
first-eigenvalue bounds on closed embedded minimal hypersurfaces `Σ^m ⊂ S^{m+1}`
(advancing **Yau's First Eigenvalue Conjecture**, 1982):

1. **Trace-free principal-curvature algebra (`Fin m → ℝ` with `∑ i, μ i = 0`)**:
   - Sharp principal-curvature supremum bound `(μ k)² ≤ ((m - 1) / m) ∑ i, (μ i)²` with
     explicit equality witness `((m - 1) c, -c, ..., -c)`.
   - Zero-calculus sum-of-squares proof of the sharp quartic moment bound
     `∑ i, (μ i)⁴ ≤ ((m² - 3 m + 3) / (m (m - 1))) (∑ i, (μ i)²)²` and the strictly sharper
     **trace-free quartic variance bound**
     `∑ i, ((μ i)² - (1 / m) ∑ j, (μ j)²)² ≤ ((m - 2)² / (m (m - 1))) (∑ i, (μ i)²)²`,
     together with the trace-free boundary Hessian contraction identity removing `(1 / m) |A|⁴`
     from Lemma 4.5 of Y. Zhao (`arXiv:2603.20890v1`, March 2026).
2. **Harmonic two-jet refined Kato inequality (`Fin d → Fin d → ℝ`, `d = m + 1`)**:
   - Zero-eigenvalue Bessel projection proof that every trace-free symmetric matrix `S`
     (`∑ i, S i i = 0`, `Sᵀ = S`) and vector `u` satisfy
     `‖S u‖² ≤ ((d - 1) / d) ‖S‖_F² ‖u‖²`, with explicit sharpness witness.
3. **Harmonic three-jet unit-sphere Ricci commutator orthogonal decomposition and
   Schoen-Simon-Yau refined Kato inequality (`Fin d → Fin d → Fin d → ℝ`)**:
   - Orthogonal decomposition `T = W + C(g)` of every three-jet `T` on `S^{m+1}` satisfying
     `T i j k = T j i k`, `∑ i, T i i k = 0`, and unit-sphere Ricci commutation
     `T i j k - T i k j = g k δ_{i j} - g j δ_{i k}`, proving
     `‖T‖_F² = ‖W‖_F² + (2 d (d - 1) / (d + 2)) ‖g‖²`,
     `‖∑_{i,j} S_{i j} W_{i j ·}‖² ≤ (d / (d + 2)) ‖S‖_F² ‖W‖_F²`, and the adaptive-`θ`
     quadratic Kato-Young estimate for `∇ |D² u|²`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section: Elementary Finset Cauchy-Schwarz Inequalities -/

/-- Standard Euclidean norm squared of a vector `v : Fin n → ℝ`. -/
def vecNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

/-- Standard Euclidean inner product of `u v : Fin n → ℝ`. -/
def vecDot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Fourth-moment sum `∑ i, (v i)⁴` of `v : Fin n → ℝ`. -/
def vecFourthSum {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 4

/-- Centered quartic variance `∑ i, ((v i)² - (1 / n) ∑ j, (v j)²)²`. -/
noncomputable def quarticVarianceSum {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ((v i) ^ 2 - (vecNormSq v) / (n : ℝ)) ^ 2

lemma vecNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Lagrange Cauchy-Schwarz inequality on any `Finset`:
`(∑ i ∈ s, a i * b i)² ≤ (∑ i ∈ s, (a i)²) * (∑ i ∈ s, (b i)²)`. -/
theorem finset_cauchy_schwarz_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hid :
      (∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2) =
        2 * ((∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) -
          (∑ i ∈ s, a i * b i) ^ 2) := by
    have hexp :
        ∀ i j : ι,
          (a i * b j - a j * b i) ^ 2 =
            (a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2 -
              2 * ((a i * b i) * (a j * b j)) := by
      intro i j; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA :
        (∑ i ∈ s, ∑ j ∈ s, (a i) ^ 2 * (b j) ^ 2) =
          (∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    have hB' :
        (∑ i ∈ s, ∑ j ∈ s, (a j) ^ 2 * (b i) ^ 2) =
          (∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
    have hC :
        (∑ i ∈ s, ∑ j ∈ s, 2 * ((a i * b i) * (a j * b j))) =
          2 * (∑ i ∈ s, a i * b i) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [sq, ← Finset.sum_mul]
    rw [hA, hB', hC]
    ring
  linarith

/-- Square-of-sum Cauchy-Schwarz inequality on any `Finset`:
`(∑ i ∈ s, f i)² ≤ s.card * ∑ i ∈ s, (f i)²`. -/
theorem finset_sq_sum_le_card_mul_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) := by
  have hcs := finset_cauchy_schwarz_sq s f (fun _ => (1 : ℝ))
  simpa [mul_comm] using hcs

lemma vecDot_sq_le_normSq_mul {n : ℕ} (u v : Fin n → ℝ) :
    (vecDot u v) ^ 2 ≤ vecNormSq u * vecNormSq v :=
  finset_cauchy_schwarz_sq Finset.univ u v

lemma vecNorm_triangle_sq {n : ℕ} (u v : Fin n → ℝ) :
    Real.sqrt (vecNormSq (fun i => u i + v i)) ≤
      Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v) := by
  have hu : 0 ≤ Real.sqrt (vecNormSq u) := Real.sqrt_nonneg _
  have hv : 0 ≤ Real.sqrt (vecNormSq v) := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq (add_nonneg hu hv)]
  refine Real.sqrt_le_sqrt ?_
  have hexp :
      vecNormSq (fun i => u i + v i) =
        vecNormSq u + vecNormSq v + 2 * vecDot u v := by
    simp only [vecNormSq, vecDot]
    have hpt : ∀ i : Fin n, (u i + v i) ^ 2 = (u i) ^ 2 + (v i) ^ 2 + 2 * (u i * v i) := by
      intro i; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq :
      (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 =
        vecNormSq u + vecNormSq v +
          2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := by
    calc
      (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 =
          (Real.sqrt (vecNormSq u)) ^ 2 + (Real.sqrt (vecNormSq v)) ^ 2 +
            2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := by ring
      _ = vecNormSq u + vecNormSq v +
            2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := by
            rw [Real.sq_sqrt (vecNormSq_nonneg u), Real.sq_sqrt (vecNormSq_nonneg v)]
  have hcs : vecDot u v ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
    rw [← Real.sqrt_mul (vecNormSq_nonneg u)]
    calc
      vecDot u v ≤ |vecDot u v| := le_abs_self _
      _ = Real.sqrt ((vecDot u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (vecNormSq u * vecNormSq v) := Real.sqrt_le_sqrt (vecDot_sq_le_normSq_mul u v)
  linarith

/-! ## Section: Minimal Hypersurface Principal-Curvature & Quartic Variance Bounds -/

/-- **Sharp Principal-Curvature Supremum Bound**:
For every trace-free principal-curvature tuple `μ : Fin m → ℝ` (`∑ i, μ i = 0`, `m ≥ 1`),
every entry satisfies `m * (μ k)² ≤ (m - 1) * ∑ i, (μ i)²`. -/
theorem traceFree_principalCurv_max_sq_mul_bound {m : ℕ} (mu : Fin m → ℝ)
    (htr : ∑ i : Fin m, mu i = 0) (k : Fin m) :
    (m : ℝ) * (mu k) ^ 2 ≤ ((m : ℝ) - 1) * vecNormSq mu := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Fin.pos k)
  have hsum_erase : ∑ j ∈ Finset.univ.erase k, mu j = -mu k := by
    have hsplit := Finset.add_sum_erase Finset.univ mu (Finset.mem_univ k)
    linarith
  have hsq_erase :
      ∑ j ∈ Finset.univ.erase k, (mu j) ^ 2 = vecNormSq mu - (mu k) ^ 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (mu j) ^ 2) (Finset.mem_univ k)
    unfold vecNormSq at hsplit ⊢
    linarith
  have hcard : ((Finset.univ.erase k).card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hcs := finset_sq_sum_le_card_mul_sq_sum (Finset.univ.erase k) mu
  rw [hsum_erase, hcard, hsq_erase] at hcs
  have hneg_sq : (-mu k) ^ 2 = (mu k) ^ 2 := by ring
  rw [hneg_sq] at hcs
  linarith

/-- Fractional form of the sharp principal-curvature supremum bound `(μ k)² ≤ ((m - 1) / m) ‖μ‖²`. -/
theorem traceFree_principalCurv_max_sq_bound {m : ℕ} (hm : 1 ≤ m) (mu : Fin m → ℝ)
    (htr : ∑ i : Fin m, mu i = 0) (k : Fin m) :
    (mu k) ^ 2 ≤ (((m : ℝ) - 1) / (m : ℝ)) * vecNormSq mu := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hmul := traceFree_principalCurv_max_sq_mul_bound mu htr k
  rw [div_mul_eq_mul_div, le_div_iff₀ hmpos, mul_comm]
  exact hmul

/-- Extremal principal-curvature tuple `((m - 1) c, -c, ..., -c)` attaining both the supremum
bound and the quartic moment / variance bounds. -/
def extremalCurvVec (m : ℕ) (c : ℝ) (i : Fin (m + 2)) : ℝ :=
  if i = 0 then ((m + 1 : ℕ) : ℝ) * c else -c

theorem extremalCurvVec_traceFree (m : ℕ) (c : ℝ) :
    ∑ i : Fin (m + 2), extremalCurvVec m c i = 0 := by
  have hsplit := Finset.add_sum_erase Finset.univ (extremalCurvVec m c) (Finset.mem_univ (0 : Fin (m + 2)))
  have herase :
      ∑ i ∈ Finset.univ.erase (0 : Fin (m + 2)), extremalCurvVec m c i =
        -((m + 1 : ℕ) : ℝ) * c := by
    have hconst :
        ∀ i ∈ Finset.univ.erase (0 : Fin (m + 2)), extremalCurvVec m c i = -c := by
      intro i hi
      simp [extremalCurvVec, Finset.ne_of_mem_erase hi]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (m + 2))), Finset.card_fin]
    simp [nsmul_eq_mul]
    ring
  have hzero : extremalCurvVec m c 0 = ((m + 1 : ℕ) : ℝ) * c := by
    simp [extremalCurvVec]
  linarith

theorem extremalCurvVec_max_sq_attained (m : ℕ) (c : ℝ) :
    ((m + 2 : ℕ) : ℝ) * (extremalCurvVec m c 0) ^ 2 =
      (((m + 2 : ℕ) : ℝ) - 1) * vecNormSq (extremalCurvVec m c) := by
  unfold vecNormSq
  rw [← Finset.add_sum_erase Finset.univ (fun i => (extremalCurvVec m c i) ^ 2)
    (Finset.mem_univ (0 : Fin (m + 2)))]
  have herase :
      ∑ i ∈ Finset.univ.erase (0 : Fin (m + 2)), (extremalCurvVec m c i) ^ 2 =
        ((m + 1 : ℕ) : ℝ) * c ^ 2 := by
    have hconst :
        ∀ i ∈ Finset.univ.erase (0 : Fin (m + 2)), (extremalCurvVec m c i) ^ 2 = c ^ 2 := by
      intro i hi
      simp [extremalCurvVec, Finset.ne_of_mem_erase hi]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (m + 2))), Finset.card_fin]
    simp [nsmul_eq_mul]
  have hzero : extremalCurvVec m c 0 = ((m + 1 : ℕ) : ℝ) * c := by
    simp [extremalCurvVec]
  rw [herase, hzero]
  push_cast
  ring

/-- Helper: given `μ : Fin m → ℝ` (`m ≥ 3`) with `∑ i, μ i = 0`, `μ k = M ≥ 0`, and `|μ i| ≤ M`
for all `i`, the zero-calculus quartic sum-of-squares identity proves
`m * (m - 1) * ∑ i, (μ i)⁴ ≤ (m² - 3 m + 3) * (∑ i, (μ i)²)²`. -/
private lemma traceFree_quartic_of_nonneg_max {m : ℕ} (hm : 3 ≤ m)
    (mu : Fin m → ℝ) (htr : ∑ i : Fin m, mu i = 0)
    (k : Fin m) (hknonneg : 0 ≤ mu k) (hmax : ∀ i : Fin m, |mu i| ≤ mu k) :
    (m : ℝ) * ((m : ℝ) - 1) * vecFourthSum mu ≤
      ((m : ℝ) ^ 2 - 3 * (m : ℝ) + 3) * (vecNormSq mu) ^ 2 := by
  set M : ℝ := mu k
  set Stwo : ℝ := vecNormSq mu
  set Sfour : ℝ := vecFourthSum mu
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm1_cube_pos : (0 : ℝ) < ((m : ℝ) - 1) ^ 3 := pow_pos hm1_pos 3
  have hM_upper : (m : ℝ) * M ^ 2 ≤ ((m : ℝ) - 1) * Stwo :=
    traceFree_principalCurv_max_sq_mul_bound mu htr k
  have hStwo_le_mM : Stwo ≤ (m : ℝ) * M ^ 2 := by
    have hpt : ∀ i ∈ (Finset.univ : Finset (Fin m)), (mu i) ^ 2 ≤ M ^ 2 := by
      intro i _
      have habs := hmax i
      rw [← sq_abs (mu i), ← sq_abs M, abs_of_nonneg hknonneg]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc
      Stwo = ∑ i : Fin m, (mu i) ^ 2 := rfl
      _ ≤ ∑ _i : Fin m, M ^ 2 := Finset.sum_le_sum hpt
      _ = (m : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hj_quad :
      ∀ j ∈ Finset.univ.erase k,
        0 ≤ ((m : ℝ) - 2) * Stwo - ((m : ℝ) - 1) * M ^ 2 -
          (((m : ℝ) - 1) * (mu j) ^ 2 + 2 * M * mu j) := by
    intro j hj
    set s₂ : Finset (Fin m) := (Finset.univ.erase k).erase j
    have hcard₂ : (s₂.card : ℝ) = (m : ℝ) - 2 := by
      have hcard_nat : s₂.card = m - 2 := by
        rw [Finset.card_erase_of_mem hj,
          Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
        omega
      rw [hcard_nat, Nat.cast_sub (by omega : 2 ≤ m)]
      norm_num
    have hsum_ek : ∑ i ∈ Finset.univ.erase k, mu i = -M := by
      have hsp := Finset.add_sum_erase Finset.univ mu (Finset.mem_univ k)
      linarith
    have hsum_s2 : ∑ i ∈ s₂, mu i = -M - mu j := by
      have hsp := Finset.add_sum_erase (Finset.univ.erase k) mu hj
      linarith
    have hsq_ek : ∑ i ∈ Finset.univ.erase k, (mu i) ^ 2 = Stwo - M ^ 2 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun i => (mu i) ^ 2) (Finset.mem_univ k)
      change mu k ^ 2 + ∑ i ∈ Finset.univ.erase k, (mu i) ^ 2 = Stwo at hsp
      linarith
    have hsq_s2 : ∑ i ∈ s₂, (mu i) ^ 2 = Stwo - M ^ 2 - (mu j) ^ 2 := by
      have hsp := Finset.add_sum_erase (Finset.univ.erase k) (fun i => (mu i) ^ 2) hj
      linarith
    have hcs := finset_sq_sum_le_card_mul_sq_sum s₂ mu
    rw [hsum_s2, hcard₂, hsq_s2] at hcs
    linarith [hcs]
  have hsum_quartic_nonneg :
      0 ≤ ∑ j ∈ Finset.univ.erase k,
        (((m : ℝ) - 2) * Stwo - ((m : ℝ) - 1) * M ^ 2 -
          (((m : ℝ) - 1) * (mu j) ^ 2 + 2 * M * mu j)) *
          (((m : ℝ) - 1) * mu j - M) ^ 2 :=
    Finset.sum_nonneg (fun j hj => mul_nonneg (hj_quad j hj) (sq_nonneg _))
  have hsum_ek1 : ∑ j ∈ Finset.univ.erase k, mu j = -M := by
    have hsp := Finset.add_sum_erase Finset.univ mu (Finset.mem_univ k)
    linarith
  have hsum_ek2 : ∑ j ∈ Finset.univ.erase k, (mu j) ^ 2 = Stwo - M ^ 2 := by
    have hsp := Finset.add_sum_erase Finset.univ (fun i => (mu i) ^ 2) (Finset.mem_univ k)
    change M ^ 2 + ∑ j ∈ Finset.univ.erase k, (mu j) ^ 2 = Stwo at hsp
    linarith
  have hsum_ek4 : ∑ j ∈ Finset.univ.erase k, (mu j) ^ 4 = Sfour - M ^ 4 := by
    have hsp := Finset.add_sum_erase Finset.univ (fun i => (mu i) ^ 4) (Finset.mem_univ k)
    change M ^ 4 + ∑ j ∈ Finset.univ.erase k, (mu j) ^ 4 = Sfour at hsp
    linarith
  have hcard_ek : ((Finset.univ.erase k).card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hpt_expand :
      ∀ y : ℝ,
        (((m : ℝ) - 2) * Stwo - ((m : ℝ) - 1) * M ^ 2 -
          (((m : ℝ) - 1) * y ^ 2 + 2 * M * y)) * (((m : ℝ) - 1) * y - M) ^ 2 =
          (-(((m : ℝ) - 1) ^ 3)) * y ^ 4 +
            (-(((m : ℝ) - 1) * (M ^ 2 * (m : ℝ) ^ 2 - 2 * M ^ 2 * (m : ℝ) - 2 * M ^ 2 -
              Stwo * (m : ℝ) ^ 2 + 3 * Stwo * (m : ℝ) - 2 * Stwo))) * y ^ 2 +
            (2 * M * ((m : ℝ) - 2) * (M ^ 2 * (m : ℝ) - Stwo * (m : ℝ) + Stwo)) * y +
            (-(M ^ 2 * (M ^ 2 * (m : ℝ) - M ^ 2 - Stwo * (m : ℝ) + 2 * Stwo))) := by
    intro y; ring
  have heval_sum :
      (∑ j ∈ Finset.univ.erase k,
        (((m : ℝ) - 2) * Stwo - ((m : ℝ) - 1) * M ^ 2 -
          (((m : ℝ) - 1) * (mu j) ^ 2 + 2 * M * mu j)) *
          (((m : ℝ) - 1) * mu j - M) ^ 2) =
        (-(((m : ℝ) - 1) ^ 3)) * (Sfour - M ^ 4) +
          (-(((m : ℝ) - 1) * (M ^ 2 * (m : ℝ) ^ 2 - 2 * M ^ 2 * (m : ℝ) - 2 * M ^ 2 -
            Stwo * (m : ℝ) ^ 2 + 3 * Stwo * (m : ℝ) - 2 * Stwo))) * (Stwo - M ^ 2) +
          (2 * M * ((m : ℝ) - 2) * (M ^ 2 * (m : ℝ) - Stwo * (m : ℝ) + Stwo)) * (-M) +
          ((m : ℝ) - 1) * (-(M ^ 2 * (M ^ 2 * (m : ℝ) - M ^ 2 - Stwo * (m : ℝ) + 2 * Stwo))) := by
    simp_rw [hpt_expand (mu _), Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hcard_ek, hsum_ek4, hsum_ek2, hsum_ek1]
  rw [heval_sum] at hsum_quartic_nonneg
  have hslack_nonneg :
      0 ≤ ((m : ℝ) - 3) * (((m : ℝ) - 1) * Stwo - (m : ℝ) * M ^ 2) *
        ((m : ℝ) * (2 * (m : ℝ) - 3) * M ^ 2 - ((m : ℝ) - 1) * Stwo) := by
    have hf1 : 0 ≤ (m : ℝ) - 3 := by linarith
    have hf2 : 0 ≤ ((m : ℝ) - 1) * Stwo - (m : ℝ) * M ^ 2 := by linarith
    have hf3 : 0 ≤ (m : ℝ) * (2 * (m : ℝ) - 3) * M ^ 2 - ((m : ℝ) - 1) * Stwo := by
      have h2m3 : 0 ≤ 2 * (m : ℝ) - 3 := by linarith
      have hmul_st : (2 * (m : ℝ) - 3) * Stwo ≤ (2 * (m : ℝ) - 3) * ((m : ℝ) * M ^ 2) :=
        mul_le_mul_of_nonneg_left hStwo_le_mM h2m3
      have hst_nn : 0 ≤ Stwo := vecNormSq_nonneg mu
      have hdiff : ((m : ℝ) - 1) * Stwo ≤ (2 * (m : ℝ) - 3) * Stwo := by
        nlinarith
      linarith
    exact mul_nonneg (mul_nonneg hf1 hf2) hf3
  have hmaster :
      (((m : ℝ) - 1) ^ 3) *
          (((m : ℝ) ^ 2 - 3 * (m : ℝ) + 3) * Stwo ^ 2 - (m : ℝ) * ((m : ℝ) - 1) * Sfour) =
        (m : ℝ) * ((m : ℝ) - 1) *
          ((-(((m : ℝ) - 1) ^ 3)) * (Sfour - M ^ 4) +
            (-(((m : ℝ) - 1) * (M ^ 2 * (m : ℝ) ^ 2 - 2 * M ^ 2 * (m : ℝ) - 2 * M ^ 2 -
              Stwo * (m : ℝ) ^ 2 + 3 * Stwo * (m : ℝ) - 2 * Stwo))) * (Stwo - M ^ 2) +
            (2 * M * ((m : ℝ) - 2) * (M ^ 2 * (m : ℝ) - Stwo * (m : ℝ) + Stwo)) * (-M) +
            ((m : ℝ) - 1) *
              (-(M ^ 2 * (M ^ 2 * (m : ℝ) - M ^ 2 - Stwo * (m : ℝ) + 2 * Stwo)))) +
        ((m : ℝ) - 1) * (((m : ℝ) - 3) * (((m : ℝ) - 1) * Stwo - (m : ℝ) * M ^ 2) *
          ((m : ℝ) * (2 * (m : ℝ) - 3) * M ^ 2 - ((m : ℝ) - 1) * Stwo)) := by
    ring
  have hrhs_nn :
      0 ≤ (((m : ℝ) - 1) ^ 3) *
        (((m : ℝ) ^ 2 - 3 * (m : ℝ) + 3) * Stwo ^ 2 - (m : ℝ) * ((m : ℝ) - 1) * Sfour) := by
    rw [hmaster]
    have hm_nn : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by positivity
    exact add_nonneg (mul_nonneg hm_nn hsum_quartic_nonneg)
      (mul_nonneg (le_of_lt hm1_pos) hslack_nonneg)
  have hsub_nn :
      0 ≤ ((m : ℝ) ^ 2 - 3 * (m : ℝ) + 3) * Stwo ^ 2 - (m : ℝ) * ((m : ℝ) - 1) * Sfour :=
    nonneg_of_mul_nonneg_right hrhs_nn hm1_cube_pos
  linarith

/-- **Sharp Trace-Free Quartic Moment Inequality (Zero-Calculus Proof)**:
For every `m ≥ 2` and every `μ : Fin m → ℝ` with `∑ i, μ i = 0`,
`m * (m - 1) * ∑ i, (μ i)⁴ ≤ (m² - 3 m + 3) * (∑ i, (μ i)²)²`. -/
theorem traceFree_quartic_moment_mul_bound {m : ℕ} (hm : 2 ≤ m) (mu : Fin m → ℝ)
    (htr : ∑ i : Fin m, mu i = 0) :
    (m : ℝ) * ((m : ℝ) - 1) * vecFourthSum mu ≤
      ((m : ℝ) ^ 2 - 3 * (m : ℝ) + 3) * (vecNormSq mu) ^ 2 := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · have htr2 : mu 0 + mu 1 = 0 := by
      simpa [Fin.sum_univ_two] using htr
    have hsq2 : vecNormSq mu = (mu 0) ^ 2 + (mu 1) ^ 2 := by
      simp [vecNormSq, Fin.sum_univ_two]
    have hfo2 : vecFourthSum mu = (mu 0) ^ 4 + (mu 1) ^ 4 := by
      simp [vecFourthSum, Fin.sum_univ_two]
    rw [hsq2, hfo2]
    have hmu1 : mu 1 = -mu 0 := by linarith
    rw [hmu1]
    norm_num
    ring_nf
    linarith
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨k, -, hkmax⟩ := Finset.exists_max_image Finset.univ (fun i => |mu i|) hne
    by_cases hsign : 0 ≤ mu k
    · exact traceFree_quartic_of_nonneg_max hm3 mu htr k hsign
        (fun i => by simpa [abs_of_nonneg hsign] using hkmax i (Finset.mem_univ i))
    · set nmu : Fin m → ℝ := fun i => -mu i
      have hntr : ∑ i : Fin m, nmu i = 0 := by
        simp [nmu, Finset.sum_neg_distrib, htr]
      have hnknonneg : 0 ≤ nmu k := by simp [nmu]; linarith
      have hnmax : ∀ i : Fin m, |nmu i| ≤ nmu k := by
        intro i
        have hi := hkmax i (Finset.mem_univ i)
        have hnk : nmu k = |mu k| := by
          simp [nmu, abs_of_neg (lt_of_not_ge hsign)]
        simpa [nmu, abs_neg, hnk] using hi
      have hres := traceFree_quartic_of_nonneg_max hm3 nmu hntr k hnknonneg hnmax
      have hsq_eq : vecNormSq nmu = vecNormSq mu := by
        unfold vecNormSq; simp [nmu]
      have hfo_eq : vecFourthSum nmu = vecFourthSum mu := by
        unfold vecFourthSum
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [nmu]; ring
      simpa [hsq_eq, hfo_eq] using hres

/-- Fractional form of the trace-free quartic moment inequality. -/
theorem traceFree_quartic_moment_bound {m : ℕ} (hm : 2 ≤ m) (mu : Fin m → ℝ)
    (htr : ∑ i : Fin m, mu i = 0) :
    vecFourthSum mu ≤
      (((m : ℝ) ^ 2 - 3 * (m : ℝ) + 3) / ((m : ℝ) * ((m : ℝ) - 1))) * (vecNormSq mu) ^ 2 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden, mul_comm]
  exact traceFree_quartic_moment_mul_bound hm mu htr

/-- Exact variance expansion `∑ i, ((μ i)² - ‖μ‖² / m)² = ∑ i, (μ i)⁴ - ‖μ‖⁴ / m`. -/
theorem quarticVarianceSum_eq {m : ℕ} (hm : 1 ≤ m) (mu : Fin m → ℝ) :
    quarticVarianceSum mu = vecFourthSum mu - (vecNormSq mu) ^ 2 / (m : ℝ) := by
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold quarticVarianceSum vecFourthSum
  have hpt :
      ∀ i : Fin m,
        ((mu i) ^ 2 - vecNormSq mu / (m : ℝ)) ^ 2 =
          (mu i) ^ 4 - 2 * (vecNormSq mu / (m : ℝ)) * (mu i) ^ 2 +
            (vecNormSq mu / (m : ℝ)) ^ 2 := by
    intro i; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  change (∑ i : Fin m, (mu i) ^ 4) - 2 * (vecNormSq mu / (m : ℝ)) * vecNormSq mu +
      (m : ℝ) * (vecNormSq mu / (m : ℝ)) ^ 2 =
    (∑ i : Fin m, (mu i) ^ 4) - (vecNormSq mu) ^ 2 / (m : ℝ)
  field_simp [hmne]
  ring

/-- **Sharp Trace-Free Quartic Variance Inequality**:
For every `m ≥ 2` and every `μ : Fin m → ℝ` with `∑ i, μ i = 0`,
`∑ i, ((μ i)² - ‖μ‖² / m)² ≤ ((m - 2)² / (m (m - 1))) ‖μ‖⁴`,
strictly improving Zhao's `((m² - 3 m + 3) / (m (m - 1))) ‖μ‖⁴` (`arXiv:2603.20890v1`, Lemma 4.5)
by `(1 / m) ‖μ‖⁴` and vanishing identically at `m = 2`. -/
theorem traceFree_quartic_variance_bound {m : ℕ} (hm : 2 ≤ m) (mu : Fin m → ℝ)
    (htr : ∑ i : Fin m, mu i = 0) :
    quarticVarianceSum mu ≤
      ((((m : ℝ) - 2) ^ 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (vecNormSq mu) ^ 2 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmne : (m : ℝ) ≠ 0 := by linarith
  have hm1ne : (m : ℝ) - 1 ≠ 0 := by linarith
  rw [quarticVarianceSum_eq (by omega) mu]
  have hmom := traceFree_quartic_moment_bound hm mu htr
  have halg :
      (((m : ℝ) ^ 2 - 3 * (m : ℝ) + 3) / ((m : ℝ) * ((m : ℝ) - 1))) * (vecNormSq mu) ^ 2 -
          (vecNormSq mu) ^ 2 / (m : ℝ) =
        ((((m : ℝ) - 2) ^ 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (vecNormSq mu) ^ 2 := by
    field_simp [hmne, hm1ne]
    ring
  linarith

/-- Strict improvement of the quartic variance constant `(m - 2)² / (m (m - 1))` over Zhao's
quartic moment constant `(m² - 3 m + 3) / (m (m - 1))` for every `m ≥ 2` and `s > 0`. -/
theorem traceFree_quartic_variance_strictly_improves_zhao {m : ℕ} (hm : 2 ≤ m)
    {s : ℝ} (hs : 0 < s) :
    ((((m : ℝ) - 2) ^ 2) / ((m : ℝ) * ((m : ℝ) - 1))) * s ^ 2 <
      (((m : ℝ) ^ 2 - 3 * (m : ℝ) + 3) / ((m : ℝ) * ((m : ℝ) - 1))) * s ^ 2 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hdiff :
      (((m : ℝ) ^ 2 - 3 * (m : ℝ) + 3) / ((m : ℝ) * ((m : ℝ) - 1))) * s ^ 2 -
        ((((m : ℝ) - 2) ^ 2) / ((m : ℝ) * ((m : ℝ) - 1))) * s ^ 2 =
          s ^ 2 / (m : ℝ) := by
    field_simp [ne_of_gt hmpos, ne_of_gt hm1pos]
    ring
  have hpos : 0 < s ^ 2 / (m : ℝ) := div_pos (sq_pos_of_pos hs) hmpos
  linarith

/-- **Refined Trace-Free Tangential Hessian Boundary Contraction**
(sharpening Lemma 4.5 of Zhao `arXiv:2603.20890v1`):
If `M : Fin m → Fin m → ℝ` is trace-free (`∑ i, M i i = 0`) and `μ : Fin m → ℝ` satisfies
`∑ i, μ i = 0`, then for every `ε` and normal-derivative jump `jump : ℝ`,
`ε * ∑ i, ∑ j, μ i * M i j * (-(if i = j then μ i * jump else 0)) ≤
  (1 / 2) * (∑ i, ∑ j, (M i j)²) +
  (ε² / 2) * (((m - 2)² / (m (m - 1))) * ‖μ‖⁴) * jump²`. -/
theorem refined_traceFree_hessian_jump_bound {m : ℕ} (hm : 2 ≤ m)
    (mu : Fin m → ℝ) (hmu : ∑ i : Fin m, mu i = 0)
    (M : Fin m → Fin m → ℝ) (hMtr : ∑ i : Fin m, M i i = 0)
    (eps jump : ℝ) :
    eps * (∑ i : Fin m, ∑ j : Fin m,
        mu i * M i j * (-(if i = j then mu i * jump else 0))) ≤
      (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2) +
        (eps ^ 2 / 2) *
          (((((m : ℝ) - 2) ^ 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (vecNormSq mu) ^ 2) *
          jump ^ 2 := by
  have hdiag :
      (∑ i : Fin m, ∑ j : Fin m,
        mu i * M i j * (-(if i = j then mu i * jump else 0))) =
      ∑ i : Fin m, (-jump) * ((mu i) ^ 2 - vecNormSq mu / (m : ℝ)) * M i i := by
    have h1 :
        (∑ i : Fin m, ∑ j : Fin m,
          mu i * M i j * (-(if i = j then mu i * jump else 0))) =
        ∑ i : Fin m, (-jump) * (mu i) ^ 2 * M i i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff :
          ∑ j ∈ Finset.univ.erase i,
            mu i * M i j * (-(if i = j then mu i * jump else 0)) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [hij]
      rw [hoff, add_zero]
      simp
      ring
    have h2 :
        (∑ i : Fin m, (-jump) * ((mu i) ^ 2 - vecNormSq mu / (m : ℝ)) * M i i) =
          (∑ i : Fin m, (-jump) * (mu i) ^ 2 * M i i) -
            ((-jump) * (vecNormSq mu / (m : ℝ))) * (∑ i : Fin m, M i i) := by
      have hpt :
          ∀ i : Fin m,
            (-jump) * ((mu i) ^ 2 - vecNormSq mu / (m : ℝ)) * M i i =
              (-jump) * (mu i) ^ 2 * M i i -
                ((-jump) * (vecNormSq mu / (m : ℝ))) * M i i := by
        intro i; ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2, hMtr, mul_zero, sub_zero]
  rw [hdiag, Finset.mul_sum]
  have hdiag_young :
      (∑ i : Fin m, eps * ((-jump) * ((mu i) ^ 2 - vecNormSq mu / (m : ℝ)) * M i i)) ≤
        (1 / 2 : ℝ) * (∑ i : Fin m, (M i i) ^ 2) +
          (eps ^ 2 / 2) * quarticVarianceSum mu * jump ^ 2 := by
    have hpt :
        ∀ i ∈ (Finset.univ : Finset (Fin m)),
          eps * ((-jump) * ((mu i) ^ 2 - vecNormSq mu / (m : ℝ)) * M i i) ≤
            (1 / 2 : ℝ) * (M i i) ^ 2 +
              (eps ^ 2 * jump ^ 2 / 2) * ((mu i) ^ 2 - vecNormSq mu / (m : ℝ)) ^ 2 := by
      intro i _
      have hsq : 0 ≤ (M i i - eps * (-jump) * ((mu i) ^ 2 - vecNormSq mu / (m : ℝ))) ^ 2 :=
        sq_nonneg _
      linarith
    calc
      (∑ i : Fin m, eps * ((-jump) * ((mu i) ^ 2 - vecNormSq mu / (m : ℝ)) * M i i))
        ≤ ∑ i : Fin m, ((1 / 2 : ℝ) * (M i i) ^ 2 +
            (eps ^ 2 * jump ^ 2 / 2) * ((mu i) ^ 2 - vecNormSq mu / (m : ℝ)) ^ 2) :=
          Finset.sum_le_sum hpt
      _ = (1 / 2 : ℝ) * (∑ i : Fin m, (M i i) ^ 2) +
            (eps ^ 2 / 2) * quarticVarianceSum mu * jump ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          unfold quarticVarianceSum
          ring
  have hM_diag_le :
      (∑ i : Fin m, (M i i) ^ 2) ≤ ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← Finset.add_sum_erase Finset.univ (fun j => (M i j) ^ 2) (Finset.mem_univ i)]
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  have hvar := traceFree_quartic_variance_bound hm mu hmu
  have hfac_nn : 0 ≤ (eps ^ 2 / 2) * jump ^ 2 := by positivity
  have hvar_mul :
      (eps ^ 2 / 2) * quarticVarianceSum mu * jump ^ 2 ≤
        (eps ^ 2 / 2) *
          (((((m : ℝ) - 2) ^ 2) / ((m : ℝ) * ((m : ℝ) - 1))) * (vecNormSq mu) ^ 2) *
          jump ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left hvar hfac_nn
    linarith
  linarith

/-! ## Section: Harmonic Two-Jet Refined Kato Inequality -/

/-- Frobenius norm squared `∑ i, ∑ j, (S i j)²` of a `d × d` real matrix. -/
def matFrobSq {d : ℕ} (S : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (S i j) ^ 2

/-- Trace `∑ i, S i i` of a `d × d` real matrix. -/
def matTrace {d : ℕ} (S : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, S i i

/-- Matrix-vector product `(S u)_i = ∑ j, S i j * u j`. -/
def matVecMul {d : ℕ} (S : Fin d → Fin d → ℝ) (u : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin d, S i j * u j

/-- Predicate for a symmetric trace-free `d × d` matrix (modeling the Hessian `D² u` of a
harmonic function `Δ u = 0`). -/
structure IsTraceFreeSymmMat {d : ℕ} (S : Fin d → Fin d → ℝ) : Prop where
  symm : ∀ i j : Fin d, S i j = S j i
  trace_zero : matTrace S = 0

lemma matFrobSq_nonneg {d : ℕ} (S : Fin d → Fin d → ℝ) : 0 ≤ matFrobSq S :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- **Harmonic Two-Jet Refined Kato Inequality (Zero-Eigenvalue Bessel Proof)**:
For every `d ≥ 2`, trace-free symmetric matrix `S : Fin d → Fin d → ℝ`, and vector
`u : Fin d → ℝ`,
`d * ‖S u‖² ≤ (d - 1) * ‖S‖_F² * ‖u‖²`. -/
theorem traceFreeSymm_matVec_normSq_mul_bound {d : ℕ} (hd : 2 ≤ d)
    (S : Fin d → Fin d → ℝ) (hS : IsTraceFreeSymmMat S) (u : Fin d → ℝ) :
    (d : ℝ) * vecNormSq (matVecMul S u) ≤ ((d : ℝ) - 1) * matFrobSq S * vecNormSq u := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  by_cases hu0 : vecNormSq u = 0
  · have hui : ∀ j : Fin d, u j = 0 := by
      intro j
      have hle : (u j) ^ 2 ≤ vecNormSq u := by
        unfold vecNormSq
        rw [← Finset.add_sum_erase Finset.univ (fun k => (u k) ^ 2) (Finset.mem_univ j)]
        linarith [Finset.sum_nonneg (s := Finset.univ.erase j) (fun k _ => sq_nonneg (u k))]
      have hsq0 : (u j) ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    have hSu0 : vecNormSq (matVecMul S u) = 0 := by
      unfold vecNormSq matVecMul
      simp [hui]
    rw [hu0, hSu0]
    norm_num
  · set N : ℝ := vecNormSq u
    have hNpos : 0 < N := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu0)
    set Su : Fin d → ℝ := matVecMul S u
    set a : ℝ := vecDot u Su
    set w : Fin d → ℝ := fun i => N * Su i - a * u i
    have huw : vecDot u w = 0 := by
      unfold vecDot
      have hpt : ∀ i : Fin d, u i * w i = N * (u i * Su i) - a * (u i) ^ 2 := by
        intro i; simp [w]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change N * a - a * N = 0
      ring
    have hw_norm : vecNormSq w = N ^ 2 * vecNormSq Su - a ^ 2 * N := by
      unfold vecNormSq
      have hpt :
          ∀ i : Fin d,
            (w i) ^ 2 = N ^ 2 * (Su i) ^ 2 - 2 * N * a * (u i * Su i) + a ^ 2 * (u i) ^ 2 := by
        intro i; simp [w]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change N ^ 2 * vecNormSq Su - 2 * N * a * a + a ^ 2 * N = N ^ 2 * vecNormSq Su - a ^ 2 * N
      ring
    set Eone : Fin d → Fin d → ℝ := fun i j => (d : ℝ) * u i * u j - if i = j then N else 0
    set Etwo : Fin d → Fin d → ℝ := fun i j => u i * w j + w i * u j
    set R : Fin d → Fin d → ℝ := fun i j =>
      2 * ((d : ℝ) - 1) * N ^ 2 * S i j - 2 * a * Eone i j - 2 * ((d : ℝ) - 1) * Etwo i j
    have hR_nn : 0 ≤ matFrobSq R := matFrobSq_nonneg R
    have hSEone : ∑ i : Fin d, ∑ j : Fin d, S i j * Eone i j = (d : ℝ) * a := by
      have hpt :
          ∀ i j : Fin d,
            S i j * Eone i j =
              (d : ℝ) * u i * (S i j * u j) - if i = j then N * S i j else 0 := by
        intro i j; simp only [Eone]; split_ifs <;> ring
      simp_rw [hpt, Finset.sum_sub_distrib]
      have h1 :
          (∑ i : Fin d, ∑ j : Fin d, (d : ℝ) * u i * (S i j * u j)) = (d : ℝ) * a := by
        have hrow : ∀ i : Fin d, (∑ j : Fin d, (d : ℝ) * u i * (S i j * u j)) = (d : ℝ) * (u i * Su i) := by
          intro i
          rw [← Finset.mul_sum]
          change (d : ℝ) * u i * Su i = (d : ℝ) * (u i * Su i)
          ring
        simp_rw [hrow, ← Finset.mul_sum]
        rfl
      have h2 :
          (∑ i : Fin d, ∑ j : Fin d, if i = j then N * S i j else (0 : ℝ)) = 0 := by
        have hrow : ∀ i : Fin d, (∑ j : Fin d, if i = j then N * S i j else (0 : ℝ)) = N * S i i := by
          intro i
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then N * S i j else (0 : ℝ)) = 0 := by
            refine Finset.sum_eq_zero (fun j hj => ?_)
            have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp [hij]
          rw [hoff, add_zero]; simp
        simp_rw [hrow, ← Finset.mul_sum]
        change N * matTrace S = 0
        rw [hS.trace_zero, mul_zero]
      rw [h1, h2, sub_zero]
    have hSEtwo : ∑ i : Fin d, ∑ j : Fin d, S i j * Etwo i j = 2 * vecDot w Su := by
      have hpt : ∀ i j : Fin d, S i j * Etwo i j = w j * (S j i * u i) + w i * (S i j * u j) := by
        intro i j; simp only [Etwo]; rw [hS.symm i j]; ring
      simp_rw [hpt, Finset.sum_add_distrib]
      have h2 : (∑ i : Fin d, ∑ j : Fin d, w i * (S i j * u j)) = vecDot w Su := by
        have hrow : ∀ i : Fin d, (∑ j : Fin d, w i * (S i j * u j)) = w i * Su i := by
          intro i; rw [← Finset.mul_sum]; rfl
        simp_rw [hrow]; rfl
      have h1 : (∑ i : Fin d, ∑ j : Fin d, w j * (S j i * u i)) = vecDot w Su := by
        rw [Finset.sum_comm]
        exact h2
      rw [h1, h2]; ring
    have hwSu : vecDot w Su = N * vecNormSq Su - a ^ 2 := by
      unfold vecDot
      have hpt : ∀ i : Fin d, w i * Su i = N * (Su i) ^ 2 - a * (u i * Su i) := by
        intro i; simp [w]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change N * vecNormSq Su - a * a = N * vecNormSq Su - a ^ 2
      ring
    have hEone_sq : matFrobSq Eone = (d : ℝ) * ((d : ℝ) - 1) * N ^ 2 := by
      unfold matFrobSq
      have hpt :
          ∀ i j : Fin d,
            (Eone i j) ^ 2 =
              (d : ℝ) ^ 2 * ((u i) ^ 2 * (u j) ^ 2) -
                (if i = j then 2 * (d : ℝ) * N * (u i) ^ 2 - N ^ 2 else 0) := by
        intro i j; simp only [Eone]; split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hpt, Finset.sum_sub_distrib]
      have h1 :
          (∑ i : Fin d, ∑ j : Fin d, (d : ℝ) ^ 2 * ((u i) ^ 2 * (u j) ^ 2)) =
            (d : ℝ) ^ 2 * N ^ 2 := by
        have hrow :
            ∀ i : Fin d,
              (∑ j : Fin d, (d : ℝ) ^ 2 * ((u i) ^ 2 * (u j) ^ 2)) =
                (d : ℝ) ^ 2 * N * (u i) ^ 2 := by
          intro i
          have hp : ∀ j : Fin d, (d : ℝ) ^ 2 * ((u i) ^ 2 * (u j) ^ 2) =
              ((d : ℝ) ^ 2 * (u i) ^ 2) * (u j) ^ 2 := fun _ => by ring
          simp_rw [hp, ← Finset.mul_sum]
          change ((d : ℝ) ^ 2 * (u i) ^ 2) * N = (d : ℝ) ^ 2 * N * (u i) ^ 2
          ring
        simp_rw [hrow, ← Finset.mul_sum]
        change (d : ℝ) ^ 2 * N * N = (d : ℝ) ^ 2 * N ^ 2
        ring
      have h2 :
          (∑ i : Fin d, ∑ j : Fin d,
            if i = j then 2 * (d : ℝ) * N * (u i) ^ 2 - N ^ 2 else (0 : ℝ)) =
              (d : ℝ) * N ^ 2 := by
        have hrow :
            ∀ i : Fin d,
              (∑ j : Fin d, if i = j then 2 * (d : ℝ) * N * (u i) ^ 2 - N ^ 2 else (0 : ℝ)) =
                2 * (d : ℝ) * N * (u i) ^ 2 - N ^ 2 := by
          intro i
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hoff :
              ∑ j ∈ Finset.univ.erase i,
                (if i = j then 2 * (d : ℝ) * N * (u i) ^ 2 - N ^ 2 else (0 : ℝ)) = 0 := by
            refine Finset.sum_eq_zero (fun j hj => ?_)
            have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp [hij]
          rw [hoff, add_zero]; simp
        simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        change 2 * (d : ℝ) * N * N - (d : ℝ) * N ^ 2 = (d : ℝ) * N ^ 2
        ring
      rw [h1, h2]; ring
    have hEtwo_sq : matFrobSq Etwo = 2 * N * vecNormSq w := by
      unfold matFrobSq
      have hpt :
          ∀ i j : Fin d,
            (Etwo i j) ^ 2 = (u i) ^ 2 * (w j) ^ 2 + (w i) ^ 2 * (u j) ^ 2 +
              2 * ((u i * w i) * (u j * w j)) := by
        intro i j; simp only [Etwo]; ring
      simp_rw [hpt, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin d, ∑ j : Fin d, (u i) ^ 2 * (w j) ^ 2) = N * vecNormSq w := by
        have hr : ∀ i : Fin d, (∑ j : Fin d, (u i) ^ 2 * (w j) ^ 2) = (u i) ^ 2 * vecNormSq w := by
          intro i; rw [← Finset.mul_sum]; rfl
        simp_rw [hr, ← Finset.sum_mul]; rfl
      have h2 : (∑ i : Fin d, ∑ j : Fin d, (w i) ^ 2 * (u j) ^ 2) = vecNormSq w * N := by
        have hr : ∀ i : Fin d, (∑ j : Fin d, (w i) ^ 2 * (u j) ^ 2) = (w i) ^ 2 * N := by
          intro i; rw [← Finset.mul_sum]; rfl
        simp_rw [hr, ← Finset.sum_mul]; rfl
      have h3 : (∑ i : Fin d, ∑ j : Fin d, 2 * ((u i * w i) * (u j * w j))) = 2 * (vecDot u w) ^ 2 := by
        have hr : ∀ i : Fin d, (∑ j : Fin d, 2 * ((u i * w i) * (u j * w j))) =
            2 * ((u i * w i) * vecDot u w) := by
          intro i
          simp_rw [← Finset.mul_sum]
          rfl
        simp_rw [hr, ← Finset.mul_sum, ← Finset.sum_mul]
        change 2 * (vecDot u w * vecDot u w) = 2 * (vecDot u w) ^ 2
        ring
      rw [h1, h2, h3, huw]
      ring
    have hEoneEtwo : ∑ i : Fin d, ∑ j : Fin d, Eone i j * Etwo i j = 0 := by
      have hpt :
          ∀ i j : Fin d,
            Eone i j * Etwo i j =
              (d : ℝ) * ((u i) ^ 2 * (u j * w j)) + (d : ℝ) * ((u i * w i) * (u j) ^ 2) -
                if i = j then 2 * N * (u i * w i) else 0 := by
        intro i j; simp only [Eone, Etwo]; split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin d, ∑ j : Fin d, (d : ℝ) * ((u i) ^ 2 * (u j * w j))) =
          (d : ℝ) * N * vecDot u w := by
        have hr : ∀ i : Fin d,
            (∑ j : Fin d, (d : ℝ) * ((u i) ^ 2 * (u j * w j))) =
              ((d : ℝ) * vecDot u w) * (u i) ^ 2 := by
          intro i
          have hp : ∀ j : Fin d, (d : ℝ) * ((u i) ^ 2 * (u j * w j)) =
              ((d : ℝ) * (u i) ^ 2) * (u j * w j) := fun _ => by ring
          simp_rw [hp, ← Finset.mul_sum]
          change ((d : ℝ) * (u i) ^ 2) * vecDot u w = ((d : ℝ) * vecDot u w) * (u i) ^ 2
          ring
        simp_rw [hr, ← Finset.mul_sum]
        change ((d : ℝ) * vecDot u w) * N = (d : ℝ) * N * vecDot u w
        ring
      have h2 : (∑ i : Fin d, ∑ j : Fin d, (d : ℝ) * ((u i * w i) * (u j) ^ 2)) =
          (d : ℝ) * vecDot u w * N := by
        have hr : ∀ i : Fin d,
            (∑ j : Fin d, (d : ℝ) * ((u i * w i) * (u j) ^ 2)) =
              ((d : ℝ) * N) * (u i * w i) := by
          intro i
          have hp : ∀ j : Fin d, (d : ℝ) * ((u i * w i) * (u j) ^ 2) =
              ((d : ℝ) * (u i * w i)) * (u j) ^ 2 := fun _ => by ring
          simp_rw [hp, ← Finset.mul_sum]
          change ((d : ℝ) * (u i * w i)) * N = ((d : ℝ) * N) * (u i * w i)
          ring
        simp_rw [hr, ← Finset.mul_sum]
        change ((d : ℝ) * N) * vecDot u w = (d : ℝ) * vecDot u w * N
        ring
      have h3 : (∑ i : Fin d, ∑ j : Fin d, if i = j then 2 * N * (u i * w i) else (0 : ℝ)) =
          2 * N * vecDot u w := by
        have hrow : ∀ i : Fin d,
            (∑ j : Fin d, if i = j then 2 * N * (u i * w i) else (0 : ℝ)) =
              2 * N * (u i * w i) := by
          intro i
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hoff :
              ∑ j ∈ Finset.univ.erase i,
                (if i = j then 2 * N * (u i * w i) else (0 : ℝ)) = 0 := by
            refine Finset.sum_eq_zero (fun j hj => ?_)
            have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp [hij]
          rw [hoff, add_zero]; simp
        simp_rw [hrow, ← Finset.mul_sum]; rfl
      rw [h1, h2, h3, huw]; ring
    have hR_eval :
        matFrobSq R =
          4 * ((d : ℝ) - 1) ^ 2 * N ^ 4 * matFrobSq S -
            4 * (d : ℝ) * ((d : ℝ) - 1) * N ^ 2 * a ^ 2 -
            8 * ((d : ℝ) - 1) ^ 2 * N * vecNormSq w := by
      unfold matFrobSq at hEone_sq hEtwo_sq ⊢
      have hpt :
          ∀ i j : Fin d,
            (R i j) ^ 2 =
              4 * ((d : ℝ) - 1) ^ 2 * N ^ 4 * (S i j) ^ 2 +
                4 * a ^ 2 * (Eone i j) ^ 2 +
                4 * ((d : ℝ) - 1) ^ 2 * (Etwo i j) ^ 2 -
                8 * ((d : ℝ) - 1) * N ^ 2 * a * (S i j * Eone i j) -
                8 * ((d : ℝ) - 1) ^ 2 * N ^ 2 * (S i j * Etwo i j) +
                8 * a * ((d : ℝ) - 1) * (Eone i j * Etwo i j) := by
        intro i j; simp only [R]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hmul2 :
          ∀ (c : ℝ) (f : Fin d → Fin d → ℝ),
            (∑ i : Fin d, ∑ j : Fin d, c * f i j) = c * ∑ i : Fin d, ∑ j : Fin d, f i j := by
        intro c f; simp_rw [← Finset.mul_sum]
      rw [hmul2, hmul2, hmul2, hmul2, hmul2, hmul2]
      change 4 * ((d : ℝ) - 1) ^ 2 * N ^ 4 * matFrobSq S +
          4 * a ^ 2 * (∑ i, ∑ j, (Eone i j) ^ 2) +
          4 * ((d : ℝ) - 1) ^ 2 * (∑ i, ∑ j, (Etwo i j) ^ 2) -
          8 * ((d : ℝ) - 1) * N ^ 2 * a * (∑ i, ∑ j, S i j * Eone i j) -
          8 * ((d : ℝ) - 1) ^ 2 * N ^ 2 * (∑ i, ∑ j, S i j * Etwo i j) +
          8 * a * ((d : ℝ) - 1) * (∑ i, ∑ j, Eone i j * Etwo i j) = _
      rw [hEone_sq, hEtwo_sq, hSEone, hSEtwo, hEoneEtwo, hwSu, hw_norm]
      unfold matFrobSq
      ring
    have hw_nn : 0 ≤ vecNormSq w := vecNormSq_nonneg w
    have hslack :
        4 * ((d : ℝ) - 1) * N ^ 3 *
            (((d : ℝ) - 1) * matFrobSq S * N - (d : ℝ) * vecNormSq Su) =
          matFrobSq R + 4 * ((d : ℝ) - 1) * ((d : ℝ) - 2) * N * vecNormSq w := by
      rw [hR_eval, hw_norm]
      ring
    have hrhs_pos :
        0 ≤ 4 * ((d : ℝ) - 1) * N ^ 3 *
            (((d : ℝ) - 1) * matFrobSq S * N - (d : ℝ) * vecNormSq Su) := by
      rw [hslack]
      have hd2 : 0 ≤ (d : ℝ) - 2 := by linarith
      exact add_nonneg hR_nn (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hd2) (le_of_lt hNpos)) hw_nn)
    have hfac_pos : 0 < 4 * ((d : ℝ) - 1) * N ^ 3 := by positivity
    have hdiff_nn : 0 ≤ ((d : ℝ) - 1) * matFrobSq S * N - (d : ℝ) * vecNormSq Su :=
      nonneg_of_mul_nonneg_right hrhs_pos hfac_pos
    linarith

/-- Fractional form of the harmonic two-jet refined Kato inequality:
`‖S u‖² ≤ ((d - 1) / d) * ‖S‖_F² * ‖u‖²`. -/
theorem traceFreeSymm_matVec_normSq_bound {d : ℕ} (hd : 2 ≤ d)
    (S : Fin d → Fin d → ℝ) (hS : IsTraceFreeSymmMat S) (u : Fin d → ℝ) :
    vecNormSq (matVecMul S u) ≤ (((d : ℝ) - 1) / (d : ℝ)) * matFrobSq S * vecNormSq u := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hmul := traceFreeSymm_matVec_normSq_mul_bound hd S hS u
  have hrw :
      (((d : ℝ) - 1) / (d : ℝ)) * matFrobSq S * vecNormSq u =
        (((d : ℝ) - 1) * matFrobSq S * vecNormSq u) / (d : ℝ) := by ring
  rw [hrw, le_div_iff₀ hdpos]
  linarith

/-- Bilinear form of the harmonic two-jet refined Kato inequality:
`(⟨S u, v⟩)² ≤ ((d - 1) / d) * ‖S‖_F² * ‖u‖² * ‖v‖²`. -/
theorem traceFreeSymm_bilinear_sq_bound {d : ℕ} (hd : 2 ≤ d)
    (S : Fin d → Fin d → ℝ) (hS : IsTraceFreeSymmMat S) (u v : Fin d → ℝ) :
    (vecDot (matVecMul S u) v) ^ 2 ≤
      (((d : ℝ) - 1) / (d : ℝ)) * matFrobSq S * vecNormSq u * vecNormSq v := by
  calc
    (vecDot (matVecMul S u) v) ^ 2
      ≤ vecNormSq (matVecMul S u) * vecNormSq v := vecDot_sq_le_normSq_mul _ _
    _ ≤ ((((d : ℝ) - 1) / (d : ℝ)) * matFrobSq S * vecNormSq u) * vecNormSq v :=
        mul_le_mul_of_nonneg_right (traceFreeSymm_matVec_normSq_bound hd S hS u) (vecNormSq_nonneg v)
    _ = (((d : ℝ) - 1) / (d : ℝ)) * matFrobSq S * vecNormSq u * vecNormSq v := by ring

/-! ## Section: Harmonic Three-Jet Unit-Sphere Ricci Commutator & Schoen-Simon-Yau Kato Bound -/

/-- Frobenius norm squared `∑ i, ∑ j, ∑ k, (T i j k)²` of a `d × d × d` 3-tensor. -/
def threeTensorFrobSq {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (T i j k) ^ 2

/-- Frobenius inner product of two `d × d × d` 3-tensors. -/
def threeTensorDot {d : ℕ} (A B : Fin d → Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, A i j k * B i j k

/-- Contraction vector `(S : T)_k = ∑ i, ∑ j, S i j * T i j k` (representing `(1 / 2) ∇_k |D² u|²`). -/
def matContractThreeTensor {d : ℕ} (S : Fin d → Fin d → ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) (k : Fin d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, S i j * T i j k

/-- Predicate for a totally symmetric trace-free 3-tensor `W` on `ℝ^d`. -/
structure IsTotallySymmTraceFreeThreeTensor {d : ℕ} (W : Fin d → Fin d → Fin d → ℝ) : Prop where
  symm_first : ∀ i j k : Fin d, W i j k = W j i k
  symm_last : ∀ i j k : Fin d, W i j k = W i k j
  trace_zero : ∀ k : Fin d, ∑ i : Fin d, W i i k = 0

/-- Predicate for the covariant 3-jet `T_{i j k} = (∇_k Hess u)_{i j}` of a harmonic function
`Δ u = 0` on the unit sphere `S^{m+1}` (`d = m + 1`) with gradient `g = +∇ u`:
`T` is symmetric and trace-free in `(i, j)` and satisfies the geometric unit-sphere Ricci commutator
`T i j k - T i k j = g j δ_{i k} - g k δ_{i j}` (so `(div Hess u)_k = ∑ i, T_{i k i} = +(d - 1) g_k`). -/
structure IsSphereHarmonicThreeJet {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ)
    (g : Fin d → ℝ) : Prop where
  symm_first : ∀ i j k : Fin d, T i j k = T j i k
  trace_first_zero : ∀ k : Fin d, ∑ i : Fin d, T i i k = 0
  ricci_commutator : ∀ i j k : Fin d,
    T i j k - T i k j = (if i = k then g j else 0) - (if i = j then g k else 0)

/-- The pure-trace unit-sphere Ricci commutator 3-tensor for `T_{i j k} = (∇_k Hess u)_{i j}` and
`g = +∇ u`:
`C(g)_{i j k} = (d / (d + 2)) (g_i δ_{j k} + g_j δ_{i k}) - (2 / (d + 2)) g_k δ_{i j}`. -/
noncomputable def sphereRicciCommutatorTensor {d : ℕ} (g : Fin d → ℝ)
    (i j k : Fin d) : ℝ :=
  ((d : ℝ) / ((d : ℝ) + 2)) * ((if j = k then g i else 0) + (if i = k then g j else 0)) -
    (2 / ((d : ℝ) + 2)) * (if i = j then g k else 0)

/-- The totally symmetric trace-free Weyl-like component `W = T - C(g)` of a sphere harmonic 3-jet. -/
noncomputable def harmonicWeylThreePart {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ)
    (g : Fin d → ℝ) (i j k : Fin d) : ℝ :=
  T i j k - sphereRicciCommutatorTensor g i j k

/-- Summing `ricci_commutator` over `i = j` and applying `trace_first_zero` yields the exact
unit-sphere divergence identity `(div Hess u)_k = ∑ i, T_{i k i} = +(d - 1) g_k`
(`div Hess u = ∇ Δ u + Ric(∇ u) = +(d - 1) ∇ u` for `Δ u = 0`). -/
theorem sphereHarmonicThreeJet_divergence_eq_ricci {d : ℕ}
    (T : Fin d → Fin d → Fin d → ℝ) (g : Fin d → ℝ)
    (hT : IsSphereHarmonicThreeJet T g) (k : Fin d) :
    (∑ i : Fin d, T i k i) = ((d : ℝ) - 1) * g k := by
  have hcomm_sum :
      (∑ i : Fin d, (T i i k - T i k i)) =
        (∑ i : Fin d, ((if i = k then g i else 0) - g k)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simpa using hT.ricci_commutator i i k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hT.trace_first_zero k] at hcomm_sum
  have hdelta : (∑ i : Fin d, if i = k then g i else (0 : ℝ)) = g k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hoff : ∑ i ∈ Finset.univ.erase k, (if i = k then g i else (0 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      simp [Finset.ne_of_mem_erase hi]
    rw [hoff, add_zero]; simp
  have hconst : (∑ _i : Fin d, g k) = (d : ℝ) * g k := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hdelta, hconst] at hcomm_sum
  linarith

/-- Unit radial gradient `g = e_{rIdx}` at the equator `r = π / 2` for the local radial harmonic
profile with `u'(r) = (sin r)^{1 - d}` on `S^d`. -/
def equatorialUnitGrad {d : ℕ} (rIdx : Fin d) (i : Fin d) : ℝ :=
  if i = rIdx then 1 else 0

/-- Covariant three-jet `T_{i j k} = (∇_k Hess u)_{i j}` at the equator `r = π / 2` of the local
radial harmonic function `u'(r) = (sin r)^{1 - d}` (`Hess u(π / 2) = 0`, `T_{rIdx rIdx rIdx} = d - 1`,
`T_{a a rIdx} = (u' cot r)'|_{π / 2} = -1` and `T_{a rIdx a} = 0` for angular `a ≠ rIdx`). -/
def equatorialPolarHarmonicThreeJet {d : ℕ} (rIdx : Fin d) (i j k : Fin d) : ℝ :=
  if k = rIdx then
    if i = j then (if i = rIdx then (d : ℝ) - 1 else -1) else 0
  else 0

/-- Direct geometric verification that the equatorial radial harmonic jet at `r = π / 2` satisfies
`IsSphereHarmonicThreeJet` with gradient `+∇ u = e_{rIdx}` and `T_{a a rIdx} = -1`,
`T_{a rIdx a} = 0`. -/
theorem equatorialPolarHarmonicThreeJet_isSphereHarmonic {d : ℕ} (rIdx : Fin d) :
    IsSphereHarmonicThreeJet (equatorialPolarHarmonicThreeJet rIdx) (equatorialUnitGrad rIdx) ∧
    ∀ a : Fin d, a ≠ rIdx →
      equatorialPolarHarmonicThreeJet rIdx a a rIdx = -1 ∧
      equatorialPolarHarmonicThreeJet rIdx a rIdx a = 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j k
    dsimp [equatorialPolarHarmonicThreeJet]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  · intro k
    dsimp [equatorialPolarHarmonicThreeJet]
    by_cases hk : k = rIdx
    · subst hk
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hoff : ∑ i ∈ Finset.univ.erase k, (if i = k then (d : ℝ) - 1 else -1) =
          -((d : ℝ) - 1) := by
        have hcongr : ∑ i ∈ Finset.univ.erase k, (if i = k then (d : ℝ) - 1 else -1) =
            ∑ _i ∈ Finset.univ.erase k, (-1 : ℝ) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp [Finset.ne_of_mem_erase hi]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_fin, nsmul_eq_mul]
        have hd1 : 1 ≤ d := Fin.pos k
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub hd1, Nat.cast_one]
        rw [hcast]
        ring
      rw [hoff]
      simp only [↓reduceIte]
      ring
    · simp [hk]
  · intro i j k
    dsimp [equatorialPolarHarmonicThreeJet, equatorialUnitGrad]
    by_cases hk : k = rIdx <;> by_cases hj : j = rIdx <;> by_cases hi : i = rIdx <;>
      by_cases hij : i = j <;> by_cases hik : i = k
    all_goals
      try (exfalso; exact hij (hi.trans hj.symm))
      try (exfalso; exact hik (hi.trans hk.symm))
      try (exfalso; exact hi (hij.trans hj))
      try (exfalso; exact hi (hik.trans hk))
      try (exfalso; exact hj (hij.symm.trans hi))
      try (exfalso; exact hk (hik.symm.trans hi))
      try (simp [hk, hj, hi, hij, hik, @eq_comm _ rIdx j, @eq_comm _ rIdx k]; try ring)
  · intro a ha
    dsimp [equatorialPolarHarmonicThreeJet]
    simp [ha]

lemma threeTensorFrobSq_nonneg {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ) :
    0 ≤ threeTensorFrobSq T :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

lemma threeTensor_cauchy_schwarz_sq {d : ℕ}
    (A B : Fin d → Fin d → Fin d → ℝ) :
    (threeTensorDot A B) ^ 2 ≤ threeTensorFrobSq A * threeTensorFrobSq B := by
  let fA : Fin d × Fin d × Fin d → ℝ := fun p => A p.1 p.2.1 p.2.2
  let fB : Fin d × Fin d × Fin d → ℝ := fun p => B p.1 p.2.1 p.2.2
  have hcs := finset_cauchy_schwarz_sq (Finset.univ : Finset (Fin d × Fin d × Fin d)) fA fB
  have hdot : (∑ p : Fin d × Fin d × Fin d, fA p * fB p) = threeTensorDot A B := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fintype.sum_prod_type]
  have hsqA : (∑ p : Fin d × Fin d × Fin d, (fA p) ^ 2) = threeTensorFrobSq A := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fintype.sum_prod_type]
  have hsqB : (∑ p : Fin d × Fin d × Fin d, (fB p) ^ 2) = threeTensorFrobSq B := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fintype.sum_prod_type]
  simpa [hdot, hsqA, hsqB] using hcs

private lemma sum_three_congr {d : ℕ} {f g : Fin d → Fin d → Fin d → ℝ}
    (h : ∀ i j k : Fin d, f i j k = g i j k) :
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, f i j k) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, g i j k := by
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => h i j k)))

/-- **Schoen-Simon-Yau Three-Jet Refined Kato Inequality**:
For every `d ≥ 2`, totally symmetric trace-free 3-tensor `W` on `ℝ^d`, and trace-free symmetric
`d × d` matrix `S`,
`(d + 2) * ‖S : W‖² ≤ d * ‖S‖_F² * ‖W‖_F²`. -/
theorem totallySymmTraceFree_contraction_normSq_mul_bound {d : ℕ} (hd : 2 ≤ d)
    (S : Fin d → Fin d → ℝ) (hS : IsTraceFreeSymmMat S)
    (W : Fin d → Fin d → Fin d → ℝ) (hW : IsTotallySymmTraceFreeThreeTensor W) :
    ((d : ℝ) + 2) * vecNormSq (matContractThreeTensor S W) ≤
      (d : ℝ) * matFrobSq S * threeTensorFrobSq W := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  set u : Fin d → ℝ := matContractThreeTensor S W
  set Su : Fin d → ℝ := matVecMul S u
  set P : Fin d → Fin d → Fin d → ℝ := fun i j k =>
    (1 / 3 : ℝ) * (S i j * u k + S j k * u i + S k i * u j) -
      (2 / (3 * ((d : ℝ) + 2))) *
        ((if j = k then Su i else 0) + (if i = k then Su j else 0) + (if i = j then Su k else 0))
  have hWP : threeTensorDot W P = vecNormSq u := by
    have hsym1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, W i j k * (S i j * u k)) = vecNormSq u := by
      rw [sum_three_congr (fun i j k => show W i j k * (S i j * u k) = u k * (S i j * W i j k) by ring)]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      have hrow : ∀ k : Fin d, (∑ j : Fin d, ∑ i : Fin d, u k * (S i j * W i j k)) = (u k) ^ 2 := by
        intro k
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        change u k * u k = (u k) ^ 2
        ring
      simp_rw [hrow]
      rfl
    have hsym2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, W i j k * (S j k * u i)) = vecNormSq u := by
      have hperm : ∀ i j k : Fin d, W i j k * (S j k * u i) = W j k i * (S j k * u i) := by
        intro i j k
        rw [hW.symm_first i j k, hW.symm_last j i k]
      rw [sum_three_congr hperm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      exact hsym1
    have hsym3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, W i j k * (S k i * u j)) = vecNormSq u := by
      have hperm : ∀ i j k : Fin d, W i j k * (S k i * u j) = W k i j * (S k i * u j) := by
        intro i j k
        rw [hW.symm_last i j k, hW.symm_first i k j]
      rw [sum_three_congr hperm]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact hsym1
    have htr1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, W i j k * (if j = k then Su i else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hjk : (∑ j : Fin d, ∑ k : Fin d, W i j k * (if j = k then Su i else 0)) =
          Su i * ∑ j : Fin d, W j j i := by
        have hrow : ∀ j : Fin d,
            (∑ k : Fin d, W i j k * (if j = k then Su i else 0)) = Su i * W j j i := by
          intro j
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          have hoff : ∑ k ∈ Finset.univ.erase j, W i j k * (if j = k then Su i else 0) = 0 := by
            refine Finset.sum_eq_zero (fun k hk => ?_)
            have hjk' : j ≠ k := (Finset.ne_of_mem_erase hk).symm
            simp [hjk']
          rw [hoff, add_zero]; simp
          rw [hW.symm_first i j j, hW.symm_last j i j]; ring
        simp_rw [hrow, ← Finset.mul_sum]
      rw [hjk, hW.trace_zero i, mul_zero]
    have htr2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, W i j k * (if i = k then Su j else 0)) = 0 := by
      have hp : ∀ i j k : Fin d,
          W i j k * (if i = k then Su j else 0) = W j i k * (if i = k then Su j else 0) := by
        intro i j k; rw [hW.symm_first i j k]
      rw [sum_three_congr hp, Finset.sum_comm]
      exact htr1
    have htr3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, W i j k * (if i = j then Su k else 0)) = 0 := by
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hij : (∑ i : Fin d, ∑ j : Fin d, W i j k * (if i = j then Su k else 0)) =
          Su k * ∑ i : Fin d, W i i k := by
        have hrow : ∀ i : Fin d,
            (∑ j : Fin d, W i j k * (if i = j then Su k else 0)) = Su k * W i i k := by
          intro i
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hoff : ∑ j ∈ Finset.univ.erase i, W i j k * (if i = j then Su k else 0) = 0 := by
            refine Finset.sum_eq_zero (fun j hj => ?_)
            have hij' : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp [hij']
          rw [hoff, add_zero]
          simp only [↓reduceIte]
          ring
        simp_rw [hrow, ← Finset.mul_sum]
      rw [hij, hW.trace_zero k, mul_zero]
    unfold threeTensorDot
    have hexp :
        ∀ i j k : Fin d,
          W i j k * P i j k =
            (1 / 3 : ℝ) * (W i j k * (S i j * u k)) +
            (1 / 3 : ℝ) * (W i j k * (S j k * u i)) +
            (1 / 3 : ℝ) * (W i j k * (S k i * u j)) -
            (2 / (3 * ((d : ℝ) + 2))) * (W i j k * (if j = k then Su i else 0)) -
            (2 / (3 * ((d : ℝ) + 2))) * (W i j k * (if i = k then Su j else 0)) -
            (2 / (3 * ((d : ℝ) + 2))) * (W i j k * (if i = j then Su k else 0)) := by
      intro i j k; simp only [P]; ring
    rw [sum_three_congr hexp]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hmul3 :
        ∀ (c : ℝ) (f : Fin d → Fin d → Fin d → ℝ),
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, c * f i j k) =
            c * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, f i j k := by
      intro c f; simp_rw [← Finset.mul_sum]
    rw [hmul3, hmul3, hmul3, hmul3, hmul3, hmul3, hsym1, hsym2, hsym3, htr1, htr2, htr3]
    ring
  set B : Fin d → Fin d → Fin d → ℝ := fun i j k =>
    (1 / 3 : ℝ) * (S i j * u k + S j k * u i + S k i * u j)
  set L : Fin d → Fin d → Fin d → ℝ := fun i j k =>
    (if j = k then Su i else 0) + (if i = k then Su j else 0) + (if i = j then Su k else 0)
  have hB_sq :
      threeTensorFrobSq B =
        (1 / 3 : ℝ) * matFrobSq S * vecNormSq u + (2 / 3 : ℝ) * vecNormSq Su := by
    unfold threeTensorFrobSq
    have hpt :
        ∀ i j k : Fin d,
          (B i j k) ^ 2 =
            (1 / 9 : ℝ) * ((S i j) ^ 2 * (u k) ^ 2) +
            (1 / 9 : ℝ) * ((S j k) ^ 2 * (u i) ^ 2) +
            (1 / 9 : ℝ) * ((S k i) ^ 2 * (u j) ^ 2) +
            (2 / 9 : ℝ) * ((S i j * u j) * (S i k * u k)) +
            (2 / 9 : ℝ) * ((S j i * u i) * (S j k * u k)) +
            (2 / 9 : ℝ) * ((S k i * u i) * (S k j * u j)) := by
      intro i j k
      have hs1 : S i j = S j i := hS.symm i j
      have hs2 : S j k = S k j := hS.symm j k
      have hs3 : S k i = S i k := hS.symm k i
      calc
        (B i j k) ^ 2
          = (1 / 9 : ℝ) * ((S i j) ^ 2 * (u k) ^ 2) +
              (1 / 9 : ℝ) * ((S j k) ^ 2 * (u i) ^ 2) +
              (1 / 9 : ℝ) * ((S k i) ^ 2 * (u j) ^ 2) +
              (2 / 9 : ℝ) * ((S i j * u j) * (S k i * u k)) +
              (2 / 9 : ℝ) * ((S i j * u i) * (S j k * u k)) +
              (2 / 9 : ℝ) * ((S k i * u i) * (S j k * u j)) := by
              simp only [B]; ring
        _ = (1 / 9 : ℝ) * ((S i j) ^ 2 * (u k) ^ 2) +
              (1 / 9 : ℝ) * ((S j k) ^ 2 * (u i) ^ 2) +
              (1 / 9 : ℝ) * ((S k i) ^ 2 * (u j) ^ 2) +
              (2 / 9 : ℝ) * ((S i j * u j) * (S i k * u k)) +
              (2 / 9 : ℝ) * ((S j i * u i) * (S j k * u k)) +
              (2 / 9 : ℝ) * ((S k i * u i) * (S k j * u j)) := by
              rw [← hs3, ← hs1, ← hs2]
    rw [sum_three_congr hpt]
    simp_rw [Finset.sum_add_distrib]
    have hmul3 :
        ∀ (c : ℝ) (f : Fin d → Fin d → Fin d → ℝ),
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, c * f i j k) =
            c * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, f i j k := by
      intro c f; simp_rw [← Finset.mul_sum]
    rw [hmul3, hmul3, hmul3, hmul3, hmul3, hmul3]
    have hdiag1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (S i j) ^ 2 * (u k) ^ 2) =
        matFrobSq S * vecNormSq u := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
    have hdiag2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (S j k) ^ 2 * (u i) ^ 2) =
        matFrobSq S * vecNormSq u := by
      rw [sum_three_congr (fun i j k => mul_comm ((S j k) ^ 2) ((u i) ^ 2))]
      simp_rw [← Finset.mul_sum]
      change ∑ i : Fin d, (u i) ^ 2 * matFrobSq S = _
      rw [← Finset.sum_mul]
      change vecNormSq u * matFrobSq S = _
      ring
    have hdiag3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (S k i) ^ 2 * (u j) ^ 2) =
        matFrobSq S * vecNormSq u := by
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact hdiag1
    have hcr1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (S i j * u j) * (S i k * u k)) =
        vecNormSq Su := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]; rfl
    have hcr2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (S j i * u i) * (S j k * u k)) =
        vecNormSq Su := by
      rw [Finset.sum_comm]; exact hcr1
    have hcr3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (S k i * u i) * (S k j * u j)) =
        vecNormSq Su := by
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact hcr1
    rw [hdiag1, hdiag2, hdiag3, hcr1, hcr2, hcr3]
    ring
  have hBL : threeTensorDot B L = 2 * vecNormSq Su := by
    have htrB1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, B i j k * (if j = k then Su i else 0)) =
        (2 / 3 : ℝ) * vecNormSq Su := by
      have hrow : ∀ i : Fin d,
          (∑ j : Fin d, ∑ k : Fin d, B i j k * (if j = k then Su i else 0)) =
            (1 / 3 : ℝ) * (Su i * (matTrace S * u i) + 2 * (Su i) ^ 2) := by
        intro i
        have hij : ∀ j : Fin d,
            (∑ k : Fin d, B i j k * (if j = k then Su i else 0)) = Su i * B i j j := by
          intro j
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          have hoff : ∑ k ∈ Finset.univ.erase j, B i j k * (if j = k then Su i else 0) = 0 := by
            refine Finset.sum_eq_zero (fun k hk => ?_)
            have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
            simp [hjk]
          rw [hoff, add_zero]; simp; ring
        simp_rw [hij]
        have hBjj : ∀ j : Fin d,
            Su i * B i j j =
              (1 / 3 : ℝ) * ((Su i * u i) * S j j + 2 * Su i * (S i j * u j)) := by
          intro j; simp only [B]; rw [hS.symm j i]; ring
        simp_rw [hBjj, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        change (1 / 3 : ℝ) * ((Su i * u i) * matTrace S + 2 * Su i * Su i) = _
        ring
      simp_rw [hrow, hS.trace_zero, zero_mul, mul_zero, zero_add, ← Finset.mul_sum]
      unfold vecNormSq
      ring
    have htrB2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, B i j k * (if i = k then Su j else 0)) =
        (2 / 3 : ℝ) * vecNormSq Su := by
      have hsymB : ∀ i j k : Fin d, B i j k = B j i k := by
        intro i j k; simp only [B]; rw [hS.symm i j, hS.symm j k, hS.symm k i]; ring
      have hp : ∀ i j k : Fin d,
          B i j k * (if i = k then Su j else 0) = B j i k * (if i = k then Su j else 0) := by
        intro i j k; rw [hsymB i j k]
      rw [sum_three_congr hp, Finset.sum_comm]
      exact htrB1
    have htrB3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, B i j k * (if i = j then Su k else 0)) =
        (2 / 3 : ℝ) * vecNormSq Su := by
      have hsymB : ∀ i j k : Fin d, B i j k = B k i j := by
        intro i j k; simp only [B]; ring
      have hp : ∀ i j k : Fin d,
          B i j k * (if i = j then Su k else 0) = B k i j * (if i = j then Su k else 0) := by
        intro i j k; rw [hsymB i j k]
      rw [sum_three_congr hp]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact htrB1
    unfold threeTensorDot
    have hexp : ∀ i j k : Fin d,
        B i j k * L i j k =
          B i j k * (if j = k then Su i else 0) +
          B i j k * (if i = k then Su j else 0) +
          B i j k * (if i = j then Su k else 0) := by
      intro i j k; simp only [L]; ring
    rw [sum_three_congr hexp]
    simp_rw [Finset.sum_add_distrib]
    rw [htrB1, htrB2, htrB3]; ring
  have hL_sq : threeTensorFrobSq L = 3 * ((d : ℝ) + 2) * vecNormSq Su := by
    unfold threeTensorFrobSq
    have hpt :
        ∀ i j k : Fin d,
          (L i j k) ^ 2 =
            (if j = k then (Su i) ^ 2 else 0) +
            (if i = k then (Su j) ^ 2 else 0) +
            (if i = j then (Su k) ^ 2 else 0) +
            2 * (if j = k ∧ i = k then (Su i) ^ 2 else 0) +
            2 * (if j = k ∧ i = j then (Su i) ^ 2 else 0) +
            2 * (if i = k ∧ i = j then (Su i) ^ 2 else 0) := by
      intro i j k
      simp only [L]
      by_cases hjk : j = k <;> by_cases hik : i = k <;> by_cases hij : i = j
      · subst hjk; subst hik; simp; ring
      · exfalso; exact hij (hik.trans hjk.symm)
      · exfalso; exact hik (hij.trans hjk)
      · subst hjk; simp [hik]
      · exfalso; exact hjk (hij.symm.trans hik)
      · subst hik; simp [hjk, hij]
      · subst hij; simp [hjk]
      · simp [hjk, hik, hij]
    rw [sum_three_congr hpt]
    simp_rw [Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, if j = k then (Su i) ^ 2 else (0 : ℝ)) =
        (d : ℝ) * vecNormSq Su := by
      have hr : ∀ i j : Fin d, (∑ k : Fin d, if j = k then (Su i) ^ 2 else (0 : ℝ)) = (Su i) ^ 2 := by
        intro i j
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hoff : ∑ k ∈ Finset.univ.erase j, (if j = k then (Su i) ^ 2 else (0 : ℝ)) = 0 := by
          refine Finset.sum_eq_zero (fun k hk => ?_)
          simp [(Finset.ne_of_mem_erase hk).symm]
        rw [hoff, add_zero]; simp
      simp_rw [hr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; rfl
    have hs2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, if i = k then (Su j) ^ 2 else (0 : ℝ)) =
        (d : ℝ) * vecNormSq Su := by
      rw [Finset.sum_comm]; exact hs1
    have hs3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, if i = j then (Su k) ^ 2 else (0 : ℝ)) =
        (d : ℝ) * vecNormSq Su := by
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact hs1
    have hd1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        2 * (if j = k ∧ i = k then (Su i) ^ 2 else (0 : ℝ))) = 2 * vecNormSq Su := by
      have hr : ∀ i : Fin d,
          (∑ j : Fin d, ∑ k : Fin d, 2 * (if j = k ∧ i = k then (Su i) ^ 2 else (0 : ℝ))) =
            2 * (Su i) ^ 2 := by
        intro i
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff1 : ∑ j ∈ Finset.univ.erase i, ∑ k : Fin d,
            2 * (if j = k ∧ i = k then (Su i) ^ 2 else (0 : ℝ)) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (fun k _ => ?_))
          have hne : j ≠ i := Finset.ne_of_mem_erase hj
          by_cases hik : i = k
          · subst hik; simp [hne]
          · simp [hik]
        rw [hoff1, add_zero]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff2 : ∑ k ∈ Finset.univ.erase i,
            2 * (if i = k ∧ i = k then (Su i) ^ 2 else (0 : ℝ)) = 0 := by
          refine Finset.sum_eq_zero (fun k hk => ?_)
          simp [(Finset.ne_of_mem_erase hk).symm]
        rw [hoff2, add_zero]; simp
      simp_rw [hr, ← Finset.mul_sum]; rfl
    have hd2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        2 * (if j = k ∧ i = j then (Su i) ^ 2 else (0 : ℝ))) = 2 * vecNormSq Su := by
      have hp : ∀ i j k : Fin d,
          2 * (if j = k ∧ i = j then (Su i) ^ 2 else (0 : ℝ)) =
            2 * (if j = k ∧ i = k then (Su i) ^ 2 else (0 : ℝ)) := by
        intro i j k
        have heqv : (j = k ∧ i = j) ↔ (j = k ∧ i = k) := by
          constructor <;> rintro ⟨h1, h2⟩
          · exact ⟨h1, h2.trans h1⟩
          · exact ⟨h1, h2.trans h1.symm⟩
        simp [heqv]
      rw [sum_three_congr hp]; exact hd1
    have hd3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        2 * (if i = k ∧ i = j then (Su i) ^ 2 else (0 : ℝ))) = 2 * vecNormSq Su := by
      have hp : ∀ i j k : Fin d,
          2 * (if i = k ∧ i = j then (Su i) ^ 2 else (0 : ℝ)) =
            2 * (if j = k ∧ i = k then (Su i) ^ 2 else (0 : ℝ)) := by
        intro i j k
        have heqv : (i = k ∧ i = j) ↔ (j = k ∧ i = k) := by
          constructor <;> rintro ⟨h1, h2⟩
          · exact ⟨h2.symm.trans h1, h1⟩
          · exact ⟨h2, h2.trans h1.symm⟩
        simp [heqv]
      rw [sum_three_congr hp]; exact hd1
    rw [hs1, hs2, hs3, hd1, hd2, hd3]; ring
  have hP_sq :
      threeTensorFrobSq P =
        (1 / 3 : ℝ) * matFrobSq S * vecNormSq u +
          (2 * (d : ℝ) / (3 * ((d : ℝ) + 2))) * vecNormSq Su := by
    unfold threeTensorFrobSq at hB_sq hL_sq ⊢
    unfold threeTensorDot at hBL
    set c : ℝ := 2 / (3 * ((d : ℝ) + 2))
    have hpt : ∀ i j k : Fin d, (P i j k) ^ 2 = (B i j k) ^ 2 - 2 * c * (B i j k * L i j k) + c ^ 2 * (L i j k) ^ 2 := by
      intro i j k; simp only [P, B, L, c]; ring
    rw [sum_three_congr hpt]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmul3 :
        ∀ (a : ℝ) (f : Fin d → Fin d → Fin d → ℝ),
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, a * f i j k) =
            a * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, f i j k := by
      intro a f; simp_rw [← Finset.mul_sum]
    rw [hmul3 (2 * c), hmul3 (c ^ 2), hB_sq, hBL, hL_sq]
    simp only [c]
    field_simp [ne_of_gt hd2pos]
    ring
  have hSu_bound := traceFreeSymm_matVec_normSq_mul_bound hd S hS u
  have hP_bound :
      ((d : ℝ) + 2) * threeTensorFrobSq P ≤ (d : ℝ) * matFrobSq S * vecNormSq u := by
    have h1 :
        3 * (d : ℝ) * ((d : ℝ) + 2) * threeTensorFrobSq P =
          (d : ℝ) * ((d : ℝ) + 2) * matFrobSq S * vecNormSq u +
            2 * (d : ℝ) * ((d : ℝ) * vecNormSq Su) := by
      rw [hP_sq]
      field_simp [ne_of_gt hd2pos]
    have hd_nn : 0 ≤ 2 * (d : ℝ) := by positivity
    have h2 :
        3 * (d : ℝ) * ((d : ℝ) + 2) * threeTensorFrobSq P ≤
          3 * (d : ℝ) * ((d : ℝ) * matFrobSq S * vecNormSq u) := by
      nlinarith [h1, mul_le_mul_of_nonneg_left hSu_bound hd_nn]
    have h3d_pos : 0 < 3 * (d : ℝ) := by positivity
    nlinarith
  have hcs := threeTensor_cauchy_schwarz_sq W P
  rw [hWP] at hcs
  have hmul_cs :
      ((d : ℝ) + 2) * (vecNormSq u) ^ 2 ≤
        threeTensorFrobSq W * ((d : ℝ) * matFrobSq S * vecNormSq u) := by
    calc
      ((d : ℝ) + 2) * (vecNormSq u) ^ 2
        ≤ ((d : ℝ) + 2) * (threeTensorFrobSq W * threeTensorFrobSq P) :=
          mul_le_mul_of_nonneg_left hcs (le_of_lt hd2pos)
      _ = threeTensorFrobSq W * (((d : ℝ) + 2) * threeTensorFrobSq P) := by ring
      _ ≤ threeTensorFrobSq W * ((d : ℝ) * matFrobSq S * vecNormSq u) :=
          mul_le_mul_of_nonneg_left hP_bound (threeTensorFrobSq_nonneg W)
  by_cases hu0 : vecNormSq u = 0
  · rw [hu0, mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (matFrobSq_nonneg S)) (threeTensorFrobSq_nonneg W)
  · have hupos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu0)
    nlinarith

/-- Fractional form of the Schoen-Simon-Yau three-jet refined Kato inequality:
`‖S : W‖² ≤ (d / (d + 2)) * ‖S‖_F² * ‖W‖_F²`. -/
theorem totallySymmTraceFree_contraction_normSq_bound {d : ℕ} (hd : 2 ≤ d)
    (S : Fin d → Fin d → ℝ) (hS : IsTraceFreeSymmMat S)
    (W : Fin d → Fin d → Fin d → ℝ) (hW : IsTotallySymmTraceFreeThreeTensor W) :
    vecNormSq (matContractThreeTensor S W) ≤
      ((d : ℝ) / ((d : ℝ) + 2)) * matFrobSq S * threeTensorFrobSq W := by
  have hd2pos : (0 : ℝ) < (d : ℝ) + 2 := by exact_mod_cast (by omega : 0 < d + 2)
  have hmul := totallySymmTraceFree_contraction_normSq_mul_bound hd S hS W hW
  have hrw :
      ((d : ℝ) / ((d : ℝ) + 2)) * matFrobSq S * threeTensorFrobSq W =
        ((d : ℝ) * matFrobSq S * threeTensorFrobSq W) / ((d : ℝ) + 2) := by ring
  rw [hrw, le_div_iff₀ hd2pos]
  linarith

/-- **Orthogonal Decomposition & Pythagoras Theorem for Sphere Harmonic Three-Jets**:
Every harmonic 3-jet `T` on the unit sphere (`IsSphereHarmonicThreeJet T g`, with
`T_{i j k} = (∇_k Hess u)_{i j}` and `g = +∇ u`) decomposes as `T = W + C(g)` where
`W = harmonicWeylThreePart T g` is totally symmetric and trace-free, `⟨W, C(g)⟩ = 0`,
`‖T‖_F² = ‖W‖_F² + (2 d (d - 1) / (d + 2)) ‖g‖²`, and for every trace-free symmetric `S`,
`(S : C(g))_k = +(2 d / (d + 2)) (S g)_k`. -/
theorem sphereHarmonicThreeJet_orthogonal_decomposition {d : ℕ} (hd : 1 ≤ d)
    (T : Fin d → Fin d → Fin d → ℝ) (g : Fin d → ℝ)
    (hT : IsSphereHarmonicThreeJet T g) :
    IsTotallySymmTraceFreeThreeTensor (harmonicWeylThreePart T g) ∧
    threeTensorDot (harmonicWeylThreePart T g) (sphereRicciCommutatorTensor g) = 0 ∧
    threeTensorFrobSq (sphereRicciCommutatorTensor g) =
      (2 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 2)) * vecNormSq g ∧
    threeTensorFrobSq T =
      threeTensorFrobSq (harmonicWeylThreePart T g) +
        (2 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 2)) * vecNormSq g ∧
    ∀ (S : Fin d → Fin d → ℝ), IsTraceFreeSymmMat S →
      ∀ k : Fin d,
        matContractThreeTensor S (sphereRicciCommutatorTensor g) k =
          (2 * (d : ℝ) / ((d : ℝ) + 2)) * matVecMul S g k := by
  have _ := hd
  have hd2pos : (0 : ℝ) < (d : ℝ) + 2 := by exact_mod_cast (by omega : 0 < d + 2)
  have hd2ne : (d : ℝ) + 2 ≠ 0 := ne_of_gt hd2pos
  set C : Fin d → Fin d → Fin d → ℝ := sphereRicciCommutatorTensor g
  set W : Fin d → Fin d → Fin d → ℝ := harmonicWeylThreePart T g
  have hC_symm1 : ∀ i j k : Fin d, C i j k = C j i k := by
    intro i j k
    simp only [C, sphereRicciCommutatorTensor]
    by_cases hij : i = j
    · subst hij; ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]; ring
  have hW_symm : IsTotallySymmTraceFreeThreeTensor W := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j k
      change T i j k - C i j k = T j i k - C j i k
      rw [hT.symm_first i j k, hC_symm1 i j k]
    · intro i j k
      have hcomm := hT.ricci_commutator i j k
      have hC_comm :
          C i j k - C i k j = (if i = k then g j else 0) - (if i = j then g k else 0) := by
        simp only [C, sphereRicciCommutatorTensor]
        by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k
        · subst hij; subst hik; simp
        · exfalso; exact hjk (hij.symm.trans hik)
        · subst hij; have hki : k ≠ i := Ne.symm hik
          simp [hik, hki]; field_simp [hd2ne]; ring
        · subst hij; have hki : k ≠ i := Ne.symm hik
          simp [hik, hki]; field_simp [hd2ne]; ring
        · exfalso; exact hij (hik.trans hjk.symm)
        · subst hik; have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]; field_simp [hd2ne]
        · subst hjk; simp [hij]
        · have hkj : k ≠ j := Ne.symm hjk
          simp [hij, hik, hjk, hkj]
      have hdiff : W i j k - W i k j = 0 := by
        change (T i j k - C i j k) - (T i k j - C i k j) = 0
        linarith
      linarith
    · intro k
      have hCtr : ∑ i : Fin d, C i i k = 0 := by
        have h1 : (∑ i : Fin d, if i = k then g i else (0 : ℝ)) = g k := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
          have hoff : ∑ i ∈ Finset.univ.erase k, (if i = k then g i else (0 : ℝ)) = 0 := by
            refine Finset.sum_eq_zero (fun i hi => ?_)
            simp [Finset.ne_of_mem_erase hi]
          rw [hoff, add_zero]; simp
        have hpt :
            ∀ i : Fin d,
              C i i k =
                (2 * (d : ℝ) / ((d : ℝ) + 2)) * (if i = k then g i else 0) +
                  (-(2 / ((d : ℝ) + 2))) * g k := by
          intro i
          simp only [C, sphereRicciCommutatorTensor]
          by_cases hik : i = k
          · subst hik; simp; field_simp [hd2ne]; ring
          · simp [hik]
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        field_simp [hd2ne]; ring
      change ∑ i : Fin d, (T i i k - C i i k) = 0
      rw [Finset.sum_sub_distrib, hT.trace_first_zero k, hCtr, sub_zero]
  have hWC_orth : threeTensorDot W C = 0 := by
    have htr1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, W i j k * (if j = k then g i else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hrow : ∀ j : Fin d,
          (∑ k : Fin d, W i j k * (if j = k then g i else 0)) = g i * W j j i := by
        intro j
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hoff : ∑ k ∈ Finset.univ.erase j, W i j k * (if j = k then g i else 0) = 0 := by
          refine Finset.sum_eq_zero (fun k hk => ?_)
          simp [(Finset.ne_of_mem_erase hk).symm]
        rw [hoff, add_zero]; simp
        rw [hW_symm.symm_first i j j, hW_symm.symm_last j i j]; ring
      simp_rw [hrow, ← Finset.mul_sum, hW_symm.trace_zero i, mul_zero]
    have htr2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, W i j k * (if i = k then g j else 0)) = 0 := by
      have hp : ∀ i j k : Fin d,
          W i j k * (if i = k then g j else 0) = W j i k * (if i = k then g j else 0) := by
        intro i j k; rw [hW_symm.symm_first i j k]
      rw [sum_three_congr hp, Finset.sum_comm]; exact htr1
    have htr3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, W i j k * (if i = j then g k else 0)) = 0 := by
      have hp : ∀ i j k : Fin d,
          W i j k * (if i = j then g k else 0) = W k i j * (if i = j then g k else 0) := by
        intro i j k; rw [hW_symm.symm_last i j k, hW_symm.symm_first i k j]
      rw [sum_three_congr hp]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact htr1
    unfold threeTensorDot
    have hexp : ∀ i j k : Fin d,
        W i j k * C i j k =
          ((d : ℝ) / ((d : ℝ) + 2)) * (W i j k * (if j = k then g i else 0)) +
          ((d : ℝ) / ((d : ℝ) + 2)) * (W i j k * (if i = k then g j else 0)) +
          (-(2 / ((d : ℝ) + 2))) * (W i j k * (if i = j then g k else 0)) := by
      intro i j k; simp only [C, sphereRicciCommutatorTensor]; ring
    rw [sum_three_congr hexp]
    simp_rw [Finset.sum_add_distrib]
    have hmul3 :
        ∀ (a : ℝ) (f : Fin d → Fin d → Fin d → ℝ),
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, a * f i j k) =
            a * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, f i j k := by
      intro a f; simp_rw [← Finset.mul_sum]
    rw [hmul3, hmul3, hmul3, htr1, htr2, htr3]; ring
  have hC_sq :
      threeTensorFrobSq C = (2 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 2)) * vecNormSq g := by
    unfold threeTensorFrobSq
    set a : ℝ := (d : ℝ) / ((d : ℝ) + 2)
    set b : ℝ := -(2 / ((d : ℝ) + 2))
    have hpt :
        ∀ i j k : Fin d,
          (C i j k) ^ 2 =
            a ^ 2 * (if j = k then (g i) ^ 2 else 0) +
            a ^ 2 * (if i = k then (g j) ^ 2 else 0) +
            b ^ 2 * (if i = j then (g k) ^ 2 else 0) +
            2 * a ^ 2 * (if j = k ∧ i = k then (g i) ^ 2 else 0) +
            2 * a * b * (if j = k ∧ i = j then (g i) ^ 2 else 0) +
            2 * a * b * (if i = k ∧ i = j then (g i) ^ 2 else 0) := by
      intro i j k
      have hCab : C i j k = a * ((if j = k then g i else 0) + (if i = k then g j else 0)) +
          b * (if i = j then g k else 0) := by
        simp only [C, sphereRicciCommutatorTensor, a, b]; ring
      rw [hCab]
      by_cases hjk : j = k <;> by_cases hik : i = k <;> by_cases hij : i = j
      · subst hjk; subst hik; simp; ring
      · exfalso; exact hij (hik.trans hjk.symm)
      · exfalso; exact hik (hij.trans hjk)
      · subst hjk; simp only [hik, and_false, ↓reduceIte]; ring
      · exfalso; exact hjk (hij.symm.trans hik)
      · subst hik; simp only [hjk, hij, and_false, false_and, ↓reduceIte]; ring
      · subst hij; simp only [hjk, false_and, ↓reduceIte]; ring
      · simp [hjk, hik, hij]
    rw [sum_three_congr hpt]
    simp_rw [Finset.sum_add_distrib]
    have hmul3 :
        ∀ (c : ℝ) (f : Fin d → Fin d → Fin d → ℝ),
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, c * f i j k) =
            c * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, f i j k := by
      intro c f; simp_rw [← Finset.mul_sum]
    rw [hmul3, hmul3, hmul3, hmul3, hmul3, hmul3]
    have hs1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, if j = k then (g i) ^ 2 else (0 : ℝ)) =
        (d : ℝ) * vecNormSq g := by
      have hr : ∀ i j : Fin d, (∑ k : Fin d, if j = k then (g i) ^ 2 else (0 : ℝ)) = (g i) ^ 2 := by
        intro i j
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hoff : ∑ k ∈ Finset.univ.erase j, (if j = k then (g i) ^ 2 else (0 : ℝ)) = 0 := by
          refine Finset.sum_eq_zero (fun k hk => ?_)
          simp [(Finset.ne_of_mem_erase hk).symm]
        rw [hoff, add_zero]; simp
      simp_rw [hr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; rfl
    have hs2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, if i = k then (g j) ^ 2 else (0 : ℝ)) =
        (d : ℝ) * vecNormSq g := by
      rw [Finset.sum_comm]; exact hs1
    have hs3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, if i = j then (g k) ^ 2 else (0 : ℝ)) =
        (d : ℝ) * vecNormSq g := by
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact hs1
    have hd1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        if j = k ∧ i = k then (g i) ^ 2 else (0 : ℝ)) = vecNormSq g := by
      have hr : ∀ i : Fin d,
          (∑ j : Fin d, ∑ k : Fin d, if j = k ∧ i = k then (g i) ^ 2 else (0 : ℝ)) = (g i) ^ 2 := by
        intro i
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff1 : ∑ j ∈ Finset.univ.erase i, ∑ k : Fin d,
            (if j = k ∧ i = k then (g i) ^ 2 else (0 : ℝ)) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (fun k _ => ?_))
          have hne : j ≠ i := Finset.ne_of_mem_erase hj
          by_cases hik : i = k
          · subst hik; simp [hne]
          · simp [hik]
        rw [hoff1, add_zero]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff2 : ∑ k ∈ Finset.univ.erase i,
            (if i = k ∧ i = k then (g i) ^ 2 else (0 : ℝ)) = 0 := by
          refine Finset.sum_eq_zero (fun k hk => ?_)
          simp [(Finset.ne_of_mem_erase hk).symm]
        rw [hoff2, add_zero]; simp
      simp_rw [hr]; rfl
    have hd2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        if j = k ∧ i = j then (g i) ^ 2 else (0 : ℝ)) = vecNormSq g := by
      have hp : ∀ i j k : Fin d,
          (if j = k ∧ i = j then (g i) ^ 2 else (0 : ℝ)) =
            (if j = k ∧ i = k then (g i) ^ 2 else (0 : ℝ)) := by
        intro i j k
        have heqv : (j = k ∧ i = j) ↔ (j = k ∧ i = k) := by
          constructor <;> rintro ⟨h1, h2⟩
          · exact ⟨h1, h2.trans h1⟩
          · exact ⟨h1, h2.trans h1.symm⟩
        simp [heqv]
      rw [sum_three_congr hp]; exact hd1
    have hd3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        if i = k ∧ i = j then (g i) ^ 2 else (0 : ℝ)) = vecNormSq g := by
      have hp : ∀ i j k : Fin d,
          (if i = k ∧ i = j then (g i) ^ 2 else (0 : ℝ)) =
            (if j = k ∧ i = k then (g i) ^ 2 else (0 : ℝ)) := by
        intro i j k
        have heqv : (i = k ∧ i = j) ↔ (j = k ∧ i = k) := by
          constructor <;> rintro ⟨h1, h2⟩
          · exact ⟨h2.symm.trans h1, h1⟩
          · exact ⟨h2, h2.trans h1.symm⟩
        simp [heqv]
      rw [sum_three_congr hp]; exact hd1
    rw [hs1, hs2, hs3, hd1, hd2, hd3]
    simp only [a, b]
    field_simp [hd2ne]
    ring
  have hT_pyth :
      threeTensorFrobSq T =
        threeTensorFrobSq W + (2 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 2)) * vecNormSq g := by
    have hpt : ∀ i j k : Fin d, (T i j k) ^ 2 = (W i j k) ^ 2 + 2 * (W i j k * C i j k) + (C i j k) ^ 2 := by
      intro i j k
      have hw : T i j k = W i j k + C i j k := by simp [W, C, harmonicWeylThreePart]
      rw [hw]; ring
    unfold threeTensorFrobSq at hC_sq ⊢
    unfold threeTensorDot at hWC_orth
    rw [sum_three_congr hpt]
    simp_rw [Finset.sum_add_distrib]
    have hmul3 :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, 2 * (W i j k * C i j k)) =
          2 * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, W i j k * C i j k := by
      simp_rw [← Finset.mul_sum]
    rw [hmul3, hWC_orth, mul_zero, add_zero, hC_sq]
  have hSC :
      ∀ (S : Fin d → Fin d → ℝ), IsTraceFreeSymmMat S →
        ∀ k : Fin d, matContractThreeTensor S C k = (2 * (d : ℝ) / ((d : ℝ) + 2)) * matVecMul S g k := by
    intro S hS k
    unfold matContractThreeTensor
    have hpt :
        ∀ i j : Fin d,
          S i j * C i j k =
            ((d : ℝ) / ((d : ℝ) + 2)) * (if j = k then S i j * g i else 0) +
            ((d : ℝ) / ((d : ℝ) + 2)) * (if i = k then S i j * g j else 0) +
            (-(2 / ((d : ℝ) + 2))) * (if i = j then S i j * g k else 0) := by
      intro i j; simp only [C, sphereRicciCommutatorTensor]
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : (∑ i : Fin d, ∑ j : Fin d, if j = k then S i j * g i else (0 : ℝ)) = matVecMul S g k := by
      have hr : ∀ i : Fin d, (∑ j : Fin d, if j = k then S i j * g i else (0 : ℝ)) = S k i * g i := by
        intro i
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have hoff : ∑ j ∈ Finset.univ.erase k, (if j = k then S i j * g i else (0 : ℝ)) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          simp [Finset.ne_of_mem_erase hj]
        rw [hoff, add_zero]; simp [hS.symm i k]
      simp_rw [hr]; rfl
    have hs2 : (∑ i : Fin d, ∑ j : Fin d, if i = k then S i j * g j else (0 : ℝ)) = matVecMul S g k := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hoff : ∑ i ∈ Finset.univ.erase k, ∑ j : Fin d, (if i = k then S i j * g j else (0 : ℝ)) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j _ => ?_))
        simp [Finset.ne_of_mem_erase hi]
      rw [hoff, add_zero]
      simp [matVecMul]
    have hs3 : (∑ i : Fin d, ∑ j : Fin d, if i = j then S i j * g k else (0 : ℝ)) = 0 := by
      have hr : ∀ i : Fin d, (∑ j : Fin d, if i = j then S i j * g k else (0 : ℝ)) = g k * S i i := by
        intro i
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then S i j * g k else (0 : ℝ)) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          simp [(Finset.ne_of_mem_erase hj).symm]
        rw [hoff, add_zero]; simp; ring
      simp_rw [hr, ← Finset.mul_sum]
      change g k * matTrace S = 0
      rw [hS.trace_zero, mul_zero]
    rw [hs1, hs2, hs3]
    field_simp [hd2ne]; ring
  exact ⟨hW_symm, hWC_orth, hC_sq, hT_pyth, hSC⟩

/-- **Adaptive-`θ` Quadratic Kato-Young Inequality for Sphere Harmonic Three-Jets**:
For every `d ≥ 2`, trace-free symmetric `S`, sphere harmonic 3-jet `T` with gradient `g`,
and positive parameters `ε > 0`, `θ > 0`:
`2 * ‖S : T‖ ≤ (((d + 2 θ) / (d + 2)) / ε) * ‖S‖_F² +
  ε * (‖T‖_F² + (1 / θ - 1) * (2 d (d - 1) / (d + 2)) * ‖g‖²)`.
When `0 < θ < 1`, the Hessian coefficient `(d + 2 θ) / (d + 2)` is strictly `< 1`, improving
Zhao's `1 / ε` (`arXiv:2603.20890v1`, Lemma 4.3) without introducing quartic cross-terms. -/
theorem sphereHarmonicThreeJet_weighted_kato_young {d : ℕ} (hd : 2 ≤ d)
    (S : Fin d → Fin d → ℝ) (hS : IsTraceFreeSymmMat S)
    (T : Fin d → Fin d → Fin d → ℝ) (g : Fin d → ℝ)
    (hT : IsSphereHarmonicThreeJet T g)
    {eps theta : ℝ} (heps : 0 < eps) (htheta : 0 < theta) :
    2 * Real.sqrt (vecNormSq (matContractThreeTensor S T)) ≤
      ((((d : ℝ) + 2 * theta) / ((d : ℝ) + 2)) / eps) * matFrobSq S +
        eps * (threeTensorFrobSq T +
          (1 / theta - 1) * (2 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 2)) * vecNormSq g) := by
  have hd2pos : (0 : ℝ) < (d : ℝ) + 2 := by exact_mod_cast (by omega : 0 < d + 2)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨hW, -, -, hT_pyth, hSC⟩ :=
    sphereHarmonicThreeJet_orthogonal_decomposition (by omega) T g hT
  set W := harmonicWeylThreePart T g
  set C := sphereRicciCommutatorTensor g
  have hadd :
      matContractThreeTensor S T =
        fun k => matContractThreeTensor S W k + matContractThreeTensor S C k := by
    ext k
    unfold matContractThreeTensor
    have hp : ∀ i j : Fin d, S i j * T i j k = S i j * W i j k + S i j * C i j k := by
      intro i j
      have hw : T i j k = W i j k + C i j k := by simp [W, C, harmonicWeylThreePart]
      rw [hw]; ring
    simp_rw [hp, Finset.sum_add_distrib]
  rw [hadd]
  have htri := vecNorm_triangle_sq (matContractThreeTensor S W) (matContractThreeTensor S C)
  have hW_kato := totallySymmTraceFree_contraction_normSq_bound hd S hS W hW
  have hW_young :
      2 * Real.sqrt (vecNormSq (matContractThreeTensor S W)) ≤
        (((d : ℝ) / ((d : ℝ) + 2)) / eps) * matFrobSq S + eps * threeTensorFrobSq W := by
    have h1 :
        Real.sqrt (vecNormSq (matContractThreeTensor S W)) ≤
          Real.sqrt (((d : ℝ) / ((d : ℝ) + 2)) * matFrobSq S * threeTensorFrobSq W) :=
      Real.sqrt_le_sqrt hW_kato
    set a := Real.sqrt ((((d : ℝ) / ((d : ℝ) + 2)) / eps) * matFrobSq S)
    set b := Real.sqrt (eps * threeTensorFrobSq W)
    have ha_sq : a ^ 2 = (((d : ℝ) / ((d : ℝ) + 2)) / eps) * matFrobSq S :=
      Real.sq_sqrt (mul_nonneg (by positivity) (matFrobSq_nonneg S))
    have hb_sq : b ^ 2 = eps * threeTensorFrobSq W :=
      Real.sq_sqrt (mul_nonneg (le_of_lt heps) (threeTensorFrobSq_nonneg W))
    have hab :
        Real.sqrt (((d : ℝ) / ((d : ℝ) + 2)) * matFrobSq S * threeTensorFrobSq W) = a * b := by
      have hprod :
          (((d : ℝ) / ((d : ℝ) + 2)) * matFrobSq S * threeTensorFrobSq W) =
            ((((d : ℝ) / ((d : ℝ) + 2)) / eps) * matFrobSq S) * (eps * threeTensorFrobSq W) := by
        field_simp [ne_of_gt heps]
      rw [hprod, Real.sqrt_mul (mul_nonneg (by positivity) (matFrobSq_nonneg S))]
    have hy : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by linarith [sq_nonneg (a - b)]
    linarith
  have hSC_norm :
      vecNormSq (matContractThreeTensor S C) ≤
        ((4 * (d : ℝ) * ((d : ℝ) - 1)) / (((d : ℝ) + 2) ^ 2)) * matFrobSq S * vecNormSq g := by
    have heq :
        vecNormSq (matContractThreeTensor S C) =
          ((2 * (d : ℝ) / ((d : ℝ) + 2)) ^ 2) * vecNormSq (matVecMul S g) := by
      unfold vecNormSq
      have hpt :
          ∀ k : Fin d,
            (matContractThreeTensor S C k) ^ 2 =
              ((2 * (d : ℝ) / ((d : ℝ) + 2)) ^ 2) * (matVecMul S g k) ^ 2 := by
        intro k; rw [hSC S hS k]; ring
      simp_rw [hpt, ← Finset.mul_sum]
    rw [heq]
    have hSg := traceFreeSymm_matVec_normSq_bound hd S hS g
    calc
      ((2 * (d : ℝ) / ((d : ℝ) + 2)) ^ 2) * vecNormSq (matVecMul S g)
        ≤ ((2 * (d : ℝ) / ((d : ℝ) + 2)) ^ 2) *
            ((((d : ℝ) - 1) / (d : ℝ)) * matFrobSq S * vecNormSq g) :=
          mul_le_mul_of_nonneg_left hSg (sq_nonneg _)
      _ = ((4 * (d : ℝ) * ((d : ℝ) - 1)) / (((d : ℝ) + 2) ^ 2)) * matFrobSq S * vecNormSq g := by
          field_simp [ne_of_gt hdpos, ne_of_gt hd2pos]
          ring
  have hC_young :
      2 * Real.sqrt (vecNormSq (matContractThreeTensor S C)) ≤
        (((2 * theta) / ((d : ℝ) + 2)) / eps) * matFrobSq S +
          (eps / theta) * (2 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 2)) * vecNormSq g := by
    have h1 :
        Real.sqrt (vecNormSq (matContractThreeTensor S C)) ≤
          Real.sqrt (((4 * (d : ℝ) * ((d : ℝ) - 1)) / (((d : ℝ) + 2) ^ 2)) *
            matFrobSq S * vecNormSq g) :=
      Real.sqrt_le_sqrt hSC_norm
    set a := Real.sqrt ((((2 * theta) / ((d : ℝ) + 2)) / eps) * matFrobSq S)
    set b := Real.sqrt ((eps / theta) *
      (2 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 2)) * vecNormSq g)
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd1_nn : 0 ≤ (d : ℝ) - 1 := by linarith
    have ha_nn : 0 ≤ (((2 * theta) / ((d : ℝ) + 2)) / eps) * matFrobSq S :=
      mul_nonneg (by positivity) (matFrobSq_nonneg S)
    have hb_nn : 0 ≤ (eps / theta) *
        (2 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 2)) * vecNormSq g :=
      mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by positivity) (le_of_lt hd2pos)))
        (vecNormSq_nonneg g)
    have ha_sq : a ^ 2 = (((2 * theta) / ((d : ℝ) + 2)) / eps) * matFrobSq S :=
      Real.sq_sqrt ha_nn
    have hb_sq : b ^ 2 = (eps / theta) *
        (2 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 2)) * vecNormSq g :=
      Real.sq_sqrt hb_nn
    have hab :
        Real.sqrt (((4 * (d : ℝ) * ((d : ℝ) - 1)) / (((d : ℝ) + 2) ^ 2)) *
          matFrobSq S * vecNormSq g) = a * b := by
      have hprod :
          (((4 * (d : ℝ) * ((d : ℝ) - 1)) / (((d : ℝ) + 2) ^ 2)) *
            matFrobSq S * vecNormSq g) =
          ((((2 * theta) / ((d : ℝ) + 2)) / eps) * matFrobSq S) *
            ((eps / theta) * (2 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 2)) * vecNormSq g) := by
        field_simp [ne_of_gt heps, ne_of_gt htheta, ne_of_gt hd2pos]
        ring
      rw [hprod, Real.sqrt_mul ha_nn]
    have hy : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by linarith [sq_nonneg (a - b)]
    linarith
  have hsum_alg :
      (((d : ℝ) / ((d : ℝ) + 2)) / eps) * matFrobSq S + eps * threeTensorFrobSq W +
        ((((2 * theta) / ((d : ℝ) + 2)) / eps) * matFrobSq S +
          (eps / theta) * (2 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 2)) * vecNormSq g) =
      ((((d : ℝ) + 2 * theta) / ((d : ℝ) + 2)) / eps) * matFrobSq S +
        eps * (threeTensorFrobSq T +
          (1 / theta - 1) * (2 * (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 2)) * vecNormSq g) := by
    rw [hT_pyth]
    field_simp [ne_of_gt heps, ne_of_gt htheta, ne_of_gt hd2pos]
    ring
  linarith

end TruthMines.YauMinimalHypersurfaceEigenvalue
