module

public import Mathlib.Analysis.Real.Sqrt
public import TruthMines.StronglyPolynomialConvexOptimization.MonotoneComplementarity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine Variational Inequalities, Convex Quadratic Programming, and Lorentz Conic Reductions

Formalizes Section 6.3 (`Corollaries 6.2` and `6.3`) of *Strongly polynomial linear programming*
over arbitrary ordered fields `K` (and `ℝ` / `ℚ` for the radical witness separation):

1. **Affine Variational Inequality ↔ KKT Equivalence (`IsAffineVISolution`, `IsAVIKKTPair`,
   `avi_iff_exists_kkt`)**:
   Over every ordered field `K`, a feasible point `x ∈ P = {x | A x ≤ b}` satisfies
   `∀ x' ∈ P, 0 ≤ (G x + c)ᵀ (x' - x)` if and only if there exists a KKT multiplier `μ ≥ 0` with
   `G x + c + Aᵀ μ = 0` and `μᵀ (b - A x) = 0`.
2. **Split-Variable Block Monotone LCP Reduction (`aviBlockMatrix`, `aviBlockVec`,
   `aviBlockMatrix_isMonotone`, `avi_kkt_of_blockMonotoneLCP`, `blockMonotoneLCP_of_avi_kkt`,
   `exists_avi_iff_exists_blockMonotoneLCP`)**:
   Writing `x = u⁺ - u⁻` (`u⁺, u⁻ ≥ 0`) on `Fin (d + (d + m))`, `aviBlockMatrix A G` is monotone
   whenever `G` is monotone, and its monotone LCP solutions correspond directly to KKT pairs
   `(x, μ)` of the affine variational inequality.
3. **Convex Quadratic Programming Optimality and Frank–Wolfe Recession Alternative
   (`qpObjective`, `convexQP_optimal_iff_avi`, `convexQP_optimal_iff_exists_kkt`,
   `frank_wolfe_quadratic_alternative`, `qpObjective_unbounded_of_recessionRay`,
   `qpObjective_lower_bound_of_decomposition`)**:
   For symmetric positive semidefinite `G`, minimizing `(1/2) xᵀ G x + cᵀ x` over `A x ≤ b` is
   equivalent to the AVI / KKT conditions; furthermore, either there exists a quadratic recession
   ray `A d ≤ 0`, `G d = 0`, `cᵀ d < 0` driving the objective to `-∞` from any feasible point, or
   `c = G v - Aᵀ μ` (`μ ≥ 0`), certifying the global lower bound `-(1/2) vᵀ G v - bᵀ μ` on `P`.
4. **Lorentz / Second-Order Cone Reductions and Radical Witness Necessity
   (`SingleLorentzFeasible`, `lorentz_zero_rhs_iff`, `lorentz_positive_perspective_iff`,
   `twoLorentz_real_iff_eq_sqrt_two`, `twoLorentz_no_rational_witness`)**:
   Proves the zero-RHS linear collapse, positive-RHS perspective convex-QP equivalence, and the
   exact `x = √2` radical necessity theorem (`quadratic.tex`, closing remark) showing that two
   rational proportional-Hessian Lorentz constraints `‖(2 x, 1)‖₂ ≤ 3` and `‖(1, 1)‖₂ ≤ x` admit no
   rational solution while uniquely forcing `x = √2` over `ℝ`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open Finset Matrix TruthMines.Core.Optimization
open scoped BigOperators Matrix

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ## Affine Variational Inequalities and Ordered-Field KKT Duality -/

/-- Solution of the affine variational inequality on `P = {x | A x ≤ b}`:
`x ∈ P` and `0 ≤ (G x + c)ᵀ (x' - x)` for all `x' ∈ P`. -/
def IsAffineVISolution {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c x : Fin d → K) : Prop :=
  A *ᵥ x ≤ b ∧ ∀ x' : Fin d → K, A *ᵥ x' ≤ b → 0 ≤ (G *ᵥ x + c) ⬝ᵥ (x' - x)

/-- KKT primal-multiplier pair `(x, μ)` for the affine variational inequality / convex QP. -/
def IsAVIKKTPair {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c x : Fin d → K) (μ : Fin m → K) : Prop :=
  A *ᵥ x ≤ b ∧ 0 ≤ μ ∧ G *ᵥ x + c + A.transpose *ᵥ μ = 0 ∧ μ ⬝ᵥ (b - A *ᵥ x) = 0

/-- **Ordered-Field AVI ↔ KKT Equivalence (`Corollary 6.2` proof, `quadratic.tex` §6.3)**:
Over every ordered field `K`, `x` solves `IsAffineVISolution A b G c x` if and only if there exists
`μ : Fin m → K` satisfying `IsAVIKKTPair A b G c x μ`. -/
theorem avi_iff_exists_kkt {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c x : Fin d → K) :
    IsAffineVISolution A b G c x ↔ ∃ μ : Fin m → K, IsAVIKKTPair A b G c x μ := by
  classical
  constructor
  · rintro ⟨hx, hvi⟩
    let g : Fin d → K := G *ᵥ x + c
    let r : Fin m → K := b - A *ᵥ x
    have hr_nonneg (i : Fin m) : 0 ≤ r i := sub_nonneg.mpr (hx i)
    let Aact : Matrix (Fin m) (Fin d) K :=
      Matrix.of fun i j => if r i = 0 then A i j else 0
    rcases Farkas.conic_farkas_alternative Aact (-g) with ⟨μ₀, hμ₀_nonneg, hAμ₀⟩ | ⟨u, hAu, hgu⟩
    · let μ : Fin m → K := fun i => if r i = 0 then μ₀ i else 0
      refine ⟨μ, hx, fun i => by dsimp [μ]; split_ifs <;> [exact hμ₀_nonneg i; exact le_rfl],
        ?_, ?_⟩
      · funext j
        have hj := congrFun hAμ₀ j
        have hsum : (A.transpose *ᵥ μ) j = (Aact.transpose *ᵥ μ₀) j := by
          simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Aact, μ, Matrix.of_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        change g j + (A.transpose *ᵥ μ) j = 0
        rw [hsum, hj]
        simp
      · refine Finset.sum_eq_zero fun i _ => ?_
        change μ i * r i = 0
        dsimp [μ]
        split_ifs with hri
        · simp [hri]
        · simp
    · exfalso
      let posIdx := Finset.univ.filter fun i : Fin m => r i ≠ 0 ∧ 0 < (A *ᵥ u) i
      let stepCandidates : Finset K :=
        insert (1 : K) (posIdx.image fun i => r i / (A *ᵥ u) i)
      have hcand_ne : stepCandidates.Nonempty := Finset.insert_nonempty _ _
      let ε : K := stepCandidates.min' hcand_ne
      have hε_pos : 0 < ε := by
        have hi_mem : ε ∈ stepCandidates := stepCandidates.min'_mem hcand_ne
        rcases Finset.mem_insert.mp hi_mem with hε1 | hmem
        · rw [hε1]; exact zero_lt_one
        · obtain ⟨i, hi_pos, hεi⟩ := Finset.mem_image.mp hmem
          rw [← hεi]
          obtain ⟨hri_ne, hAui_pos⟩ := (Finset.mem_filter.mp hi_pos).2
          have hri_pos : 0 < r i := lt_of_le_of_ne (hr_nonneg i) (Ne.symm hri_ne)
          exact div_pos hri_pos hAui_pos
      have hfeas : A *ᵥ (x + ε • u) ≤ b := by
        intro i
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        change (A *ᵥ x) i + ε * (A *ᵥ u) i ≤ b i
        have hgoal : ε * (A *ᵥ u) i ≤ r i := by
          by_cases hri : r i = 0
          · have hAact_i : (A *ᵥ u) i ≤ 0 := by
              have h := hAu i
              simpa [Aact, Matrix.mulVec, dotProduct, hri] using h
            have : ε * (A *ᵥ u) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hAact_i
            linarith
          · by_cases hAui : 0 < (A *ᵥ u) i
            · have hi_in : r i / (A *ᵥ u) i ∈ stepCandidates :=
                Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri, hAui⟩))
              have hε_le : ε ≤ r i / (A *ᵥ u) i := stepCandidates.min'_le _ hi_in
              exact (le_div_iff₀ hAui).mp hε_le
            · have : ε * (A *ᵥ u) i ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hε_pos.le (le_of_not_gt hAui)
              linarith [hr_nonneg i]
        dsimp [r] at hgoal
        linarith
      have hvi_step := hvi (x + ε • u) hfeas
      have hsimp_diff : (x + ε • u) - x = ε • u := by simp
      rw [hsimp_diff, dotProduct_smul, smul_eq_mul] at hvi_step
      rw [neg_dotProduct] at hgu
      have hneg : ε * (g ⬝ᵥ u) < 0 := mul_neg_of_pos_of_neg hε_pos (neg_pos.mp hgu)
      linarith
  · rintro ⟨μ, hx, hμ0, hstat, hcomp⟩
    refine ⟨hx, fun x' hx' => ?_⟩
    have hg_eq : G *ᵥ x + c = -(A.transpose *ᵥ μ) := eq_neg_of_add_eq_zero_left hstat
    rw [hg_eq, neg_dotProduct]
    have htrans : (A.transpose *ᵥ μ) ⬝ᵥ (x' - x) = μ ⬝ᵥ (A *ᵥ x') - μ ⬝ᵥ (A *ᵥ x) := by
      rw [dotProduct_sub, dotProduct_comm (A.transpose *ᵥ μ) x',
        dotProduct_comm (A.transpose *ᵥ μ) x, Matrix.dotProduct_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.vecMul_transpose,
        dotProduct_comm _ μ, dotProduct_comm _ μ]
    have hcomp' : μ ⬝ᵥ (A *ᵥ x) = μ ⬝ᵥ b := by
      rw [dotProduct_sub] at hcomp
      linarith
    have hle : μ ⬝ᵥ (A *ᵥ x') ≤ μ ⬝ᵥ b := by
      have : 0 ≤ μ ⬝ᵥ (b - A *ᵥ x') :=
        dotProduct_nonneg_of_nonneg hμ0 (fun i => sub_nonneg.mpr (hx' i))
      rw [dotProduct_sub] at this
      linarith
    linarith

/-! ## Split-Variable Block Monotone LCP Reduction (`x = u⁺ - u⁻`) -/

/-- Pack `(uPos, uNeg, μ) ∈ K^d × K^d × K^m` into `Fin (d + (d + m)) → K`. -/
def packAVI {m d : Nat} (uPos uNeg : Fin d → K) (μ : Fin m → K) : Fin (d + (d + m)) → K :=
  Fin.addCases uPos (Fin.addCases uNeg μ)

/-- Extract `uPos : Fin d → K` from `z : Fin (d + (d + m)) → K`. -/
def unpackPos {m d : Nat} (z : Fin (d + (d + m)) → K) : Fin d → K :=
  fun i => z (Fin.castAdd (d + m) i)

/-- Extract `uNeg : Fin d → K` from `z : Fin (d + (d + m)) → K`. -/
def unpackNeg {m d : Nat} (z : Fin (d + (d + m)) → K) : Fin d → K :=
  fun i => z (Fin.natAdd d (Fin.castAdd m i))

/-- Extract `μ : Fin m → K` from `z : Fin (d + (d + m)) → K`. -/
def unpackMul {m d : Nat} (z : Fin (d + (d + m)) → K) : Fin m → K :=
  fun j => z (Fin.natAdd d (Fin.natAdd d j))

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem packAVI_eta {m d : Nat} (z : Fin (d + (d + m)) → K) :
    packAVI (unpackPos z) (unpackNeg z) (unpackMul z) = z := by
  funext r
  unfold packAVI unpackPos unpackNeg unpackMul
  refine Fin.addCases (fun i => ?_) (fun r' => Fin.addCases (fun i => ?_) (fun j => ?_) r') r <;>
    simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dotProduct_packAVI {m d : Nat} (u₁ v₁ u₂ v₂ : Fin d → K) (μ₁ μ₂ : Fin m → K) :
    packAVI u₁ v₁ μ₁ ⬝ᵥ packAVI u₂ v₂ μ₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ + μ₁ ⬝ᵥ μ₂ := by
  simp only [dotProduct, packAVI]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp [add_assoc]

/-- Block monotone LCP matrix `M = [[G, -G, Aᵀ], [-G, G, -Aᵀ], [-A, A, 0]]` on
`Fin (d + (d + m))` from `Corollary 6.2` (`quadratic.tex` §6.3). -/
def aviBlockMatrix {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (G : Matrix (Fin d) (Fin d) K) : Matrix (Fin (d + (d + m))) (Fin (d + (d + m))) K :=
  Matrix.of fun r c =>
    Fin.addCases
      (fun i => Fin.addCases (fun j => G i j) (Fin.addCases (fun j => -G i j) (fun k => A k i)) c)
      (Fin.addCases
        (fun i => Fin.addCases (fun j => -G i j) (Fin.addCases (fun j => G i j) (fun k => -A k i)) c)
        (fun k => Fin.addCases (fun j => -A k j) (Fin.addCases (fun j => A k j) (fun _ => 0)) c))
      r

/-- Block LCP vector `q = (c, -c, b)` on `Fin (d + (d + m))`. -/
def aviBlockVec {m d : Nat} (c : Fin d → K) (b : Fin m → K) : Fin (d + (d + m)) → K :=
  packAVI c (-c) b

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Action of `aviBlockMatrix A G` on `z` decomposed into `(uPos, uNeg, μ)`. -/
theorem aviBlockMatrix_mulVec {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (G : Matrix (Fin d) (Fin d) K) (z : Fin (d + (d + m)) → K) :
    aviBlockMatrix A G *ᵥ z =
      packAVI
        (G *ᵥ (unpackPos z - unpackNeg z) + A.transpose *ᵥ unpackMul z)
        (-(G *ᵥ (unpackPos z - unpackNeg z) + A.transpose *ᵥ unpackMul z))
        (-(A *ᵥ (unpackPos z - unpackNeg z))) := by
  funext r
  unfold aviBlockMatrix packAVI unpackPos unpackNeg unpackMul
  refine Fin.addCases (fun i => ?_) (fun r' => Fin.addCases (fun i => ?_) (fun k => ?_) r') r
  · simp only [Fin.addCases_left, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.transpose_apply, Pi.add_apply, Pi.sub_apply]
    rw [Fin.sum_univ_add, Fin.sum_univ_add, ← add_assoc]
    simp only [Fin.addCases_left, Fin.addCases_right]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · simp only [Fin.addCases_right, Fin.addCases_left, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.transpose_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    have h1 :
        (∑ j : Fin d, -G i j * z (Fin.castAdd (d + m) j)) +
          ∑ j : Fin d, G i j * z (Fin.natAdd d (Fin.castAdd m j)) =
          -(∑ j : Fin d, G i j * (z (Fin.castAdd (d + m) j) - z (Fin.natAdd d (Fin.castAdd m j)))) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h2 :
        (∑ l : Fin m, -A l i * z (Fin.natAdd d (Fin.natAdd d l))) =
          -(∑ l : Fin m, A l i * z (Fin.natAdd d (Fin.natAdd d l))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [← add_assoc, h1, h2]
    ring
  · simp only [Fin.addCases_right, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.neg_apply, Pi.sub_apply]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Skew-cancellation quadratic identity: `zᵀ (aviBlockMatrix A G) z = (u⁺ - u⁻)ᵀ G (u⁺ - u⁻)`. -/
theorem aviBlockMatrix_quadForm {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (G : Matrix (Fin d) (Fin d) K) (z : Fin (d + (d + m)) → K) :
    z ⬝ᵥ (aviBlockMatrix A G *ᵥ z) =
      (unpackPos z - unpackNeg z) ⬝ᵥ (G *ᵥ (unpackPos z - unpackNeg z)) := by
  rw [aviBlockMatrix_mulVec]
  conv_lhs => arg 1; rw [← packAVI_eta z]
  rw [dotProduct_packAVI]
  let x := unpackPos z - unpackNeg z
  let μ := unpackMul z
  have h1 :
      unpackPos z ⬝ᵥ (G *ᵥ x + A.transpose *ᵥ μ) +
        unpackNeg z ⬝ᵥ -(G *ᵥ x + A.transpose *ᵥ μ) =
        x ⬝ᵥ (G *ᵥ x) + x ⬝ᵥ (A.transpose *ᵥ μ) := by
    rw [dotProduct_neg, ← sub_eq_add_neg, ← sub_dotProduct, dotProduct_add]
  have h2 : x ⬝ᵥ (A.transpose *ᵥ μ) + μ ⬝ᵥ -(A *ᵥ x) = 0 := by
    rw [dotProduct_neg, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm _ μ]
    ring
  change (unpackPos z ⬝ᵥ (G *ᵥ x + A.transpose *ᵥ μ) +
      unpackNeg z ⬝ᵥ -(G *ᵥ x + A.transpose *ᵥ μ)) + μ ⬝ᵥ -(A *ᵥ x) = x ⬝ᵥ (G *ᵥ x)
  rw [h1, add_assoc, h2, add_zero]

omit [IsStrictOrderedRing K] in
/-- Monotonicity of `G` transfers immediately to `aviBlockMatrix A G`. -/
theorem aviBlockMatrix_isMonotone {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    {G : Matrix (Fin d) (Fin d) K} (hG : IsMonotoneMatrix G) :
    IsMonotoneMatrix (aviBlockMatrix A G) := by
  intro z
  rw [aviBlockMatrix_quadForm]
  exact hG _

/-- Every solution `z` of the block monotone LCP `(aviBlockMatrix A G, aviBlockVec c b)` yields a
valid KKT pair `(unpackPos z - unpackNeg z, unpackMul z)` for the AVI. -/
theorem avi_kkt_of_blockMonotoneLCP {m d : Nat} {A : Matrix (Fin m) (Fin d) K}
    {b : Fin m → K} {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    {z : Fin (d + (d + m)) → K}
    (hz : MonotoneLCPSolution (aviBlockMatrix A G) (aviBlockVec c b) z) :
    IsAVIKKTPair A b G c (unpackPos z - unpackNeg z) (unpackMul z) := by
  rcases hz with ⟨hz0, hw0, hgap⟩
  let x := unpackPos z - unpackNeg z
  let μ := unpackMul z
  let g := G *ᵥ x + c + A.transpose *ᵥ μ
  have hw_eq :
      aviBlockMatrix A G *ᵥ z + aviBlockVec c b = packAVI g (-g) (b - A *ᵥ x) := by
    rw [aviBlockMatrix_mulVec]
    unfold aviBlockVec packAVI
    funext r
    refine Fin.addCases (fun i => ?_) (fun r' => Fin.addCases (fun i => ?_) (fun k => ?_) r') r <;>
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Fin.addCases_left, Fin.addCases_right,
        g, x, μ]
      ring
  have hg_pos : 0 ≤ g := fun i => by
    have := hw0 (Fin.castAdd (d + m) i)
    rw [hw_eq] at this
    simpa [packAVI] using this
  have hg_neg : 0 ≤ -g := fun i => by
    have := hw0 (Fin.natAdd d (Fin.castAdd m i))
    rw [hw_eq] at this
    simpa [packAVI] using this
  have hg_zero : g = 0 := funext fun i => le_antisymm (neg_nonneg.mp (hg_neg i)) (hg_pos i)
  have hfeas : A *ᵥ x ≤ b := fun k => by
    have := hw0 (Fin.natAdd d (Fin.natAdd d k))
    rw [hw_eq] at this
    have hk : 0 ≤ (b - A *ᵥ x) k := by simpa [packAVI] using this
    exact sub_nonneg.mp hk
  have hμ0 : 0 ≤ μ := fun k => hz0 (Fin.natAdd d (Fin.natAdd d k))
  have hcomp : μ ⬝ᵥ (b - A *ᵥ x) = 0 := by
    have hgap' := hgap
    rw [hw_eq] at hgap'
    conv_lhs at hgap' => arg 1; rw [← packAVI_eta z]
    rw [dotProduct_packAVI, hg_zero, neg_zero, dotProduct_zero, dotProduct_zero,
      zero_add, zero_add] at hgap'
    exact hgap'
  exact ⟨hfeas, hμ0, hg_zero, hcomp⟩

/-- Conversely, every KKT pair `(x, μ)` lifts via `u⁺ = max x 0`, `u⁻ = max (-x) 0` to a solution
of the block monotone LCP. -/
theorem blockMonotoneLCP_of_avi_kkt {m d : Nat} {A : Matrix (Fin m) (Fin d) K}
    {b : Fin m → K} {G : Matrix (Fin d) (Fin d) K} {c x : Fin d → K} {μ : Fin m → K}
    (hkkt : IsAVIKKTPair A b G c x μ) :
    let uPos : Fin d → K := fun i => max (x i) 0
    let uNeg : Fin d → K := fun i => max (-x i) 0
    MonotoneLCPSolution (aviBlockMatrix A G) (aviBlockVec c b) (packAVI uPos uNeg μ) ∧
      uPos - uNeg = x := by
  rcases hkkt with ⟨hx, hμ0, hstat, hcomp⟩
  intro uPos uNeg
  have hdiff : uPos - uNeg = x := by
    funext i
    dsimp [uPos, uNeg]
    rcases le_total 0 (x i) with hxi | hxi
    · rw [max_eq_left hxi, max_eq_right (neg_nonpos.mpr hxi), sub_zero]
    · rw [max_eq_right hxi, max_eq_left (neg_nonneg.mpr hxi), zero_sub, neg_neg]
  let z := packAVI uPos uNeg μ
  have hupos : unpackPos z = uPos := by funext i; simp [z, packAVI, unpackPos]
  have huneg : unpackNeg z = uNeg := by funext i; simp [z, packAVI, unpackNeg]
  have humul : unpackMul z = μ := by funext k; simp [z, packAVI, unpackMul]
  have hw_eq : aviBlockMatrix A G *ᵥ z + aviBlockVec c b = packAVI 0 0 (b - A *ᵥ x) := by
    rw [aviBlockMatrix_mulVec, hupos, huneg, humul, hdiff]
    unfold aviBlockVec packAVI
    funext r
    refine Fin.addCases (fun i => ?_) (fun r' => Fin.addCases (fun i => ?_) (fun k => ?_) r') r
    · have hi := congrFun hstat i
      simp only [Pi.add_apply, Pi.zero_apply, Fin.addCases_left] at hi ⊢
      linarith
    · have hi := congrFun hstat i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Fin.addCases_right,
        Fin.addCases_left] at hi ⊢
      linarith
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Fin.addCases_right]
      ring
  refine ⟨⟨?_, ?_, ?_⟩, hdiff⟩
  · intro r
    change 0 ≤ packAVI uPos uNeg μ r
    unfold packAVI
    refine Fin.addCases (fun i => ?_) (fun r' => Fin.addCases (fun i => ?_) (fun k => ?_) r') r
    · simp [uPos]
    · simp [uNeg]
    · simpa using hμ0 k
  · intro r
    change 0 ≤ (aviBlockMatrix A G *ᵥ z + aviBlockVec c b) r
    rw [hw_eq]
    unfold packAVI
    refine Fin.addCases (fun i => ?_) (fun r' => Fin.addCases (fun i => ?_) (fun k => ?_) r') r
    · simp
    · simp
    · simpa using sub_nonneg.mpr (hx k)
  · rw [hw_eq]
    rw [dotProduct_packAVI, dotProduct_zero, dotProduct_zero, zero_add, zero_add, hcomp]

/-- Exact solvability equivalence between the AVI and its block monotone LCP over `K`. -/
theorem exists_avi_iff_exists_blockMonotoneLCP {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K) :
    (∃ x : Fin d → K, IsAffineVISolution A b G c x) ↔
      ∃ z : Fin (d + (d + m)) → K,
        MonotoneLCPSolution (aviBlockMatrix A G) (aviBlockVec c b) z := by
  constructor
  · rintro ⟨x, havi⟩
    obtain ⟨μ, hkkt⟩ := (avi_iff_exists_kkt A b G c x).mp havi
    exact ⟨_, (blockMonotoneLCP_of_avi_kkt hkkt).1⟩
  · rintro ⟨z, hz⟩
    exact ⟨unpackPos z - unpackNeg z,
      (avi_iff_exists_kkt A b G c _).mpr ⟨unpackMul z, avi_kkt_of_blockMonotoneLCP hz⟩⟩

/-! ## Convex Quadratic Programming: Optimality and Frank–Wolfe Alternative -/

/-- Convex quadratic objective `f(x) = (1/2) xᵀ G x + cᵀ x`. -/
def qpObjective {d : Nat} (G : Matrix (Fin d) (Fin d) K) (c x : Fin d → K) : K :=
  (1 / 2 : K) * (x ⬝ᵥ (G *ᵥ x)) + c ⬝ᵥ x

/-- Exact second-order Taylor identity for symmetric `G`. -/
theorem qpObjective_sub_eq {d : Nat} {G : Matrix (Fin d) (Fin d) K} (hSymm : G.IsSymm)
    (c x x' : Fin d → K) :
    qpObjective G c x' - qpObjective G c x =
      (G *ᵥ x + c) ⬝ᵥ (x' - x) + (1 / 2 : K) * ((x' - x) ⬝ᵥ (G *ᵥ (x' - x))) := by
  unfold qpObjective
  have hquad :
      (x' - x) ⬝ᵥ (G *ᵥ (x' - x)) =
        x' ⬝ᵥ (G *ᵥ x') - 2 * ((G *ᵥ x) ⬝ᵥ (x' - x)) - x ⬝ᵥ (G *ᵥ x) := by
    have hcomm : x' ⬝ᵥ (G *ᵥ x) = x ⬝ᵥ (G *ᵥ x') := symm_dotProduct_mulVec_comm hSymm x' x
    have hgx : (G *ᵥ x) ⬝ᵥ x' = x ⬝ᵥ (G *ᵥ x') := by
      rw [dotProduct_comm, hcomm]
    have hgx0 : (G *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (G *ᵥ x) := dotProduct_comm _ _
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_sub,
      hcomm, hgx, hgx0]
    ring
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  rw [hquad, add_dotProduct, dotProduct_sub c]
  field_simp [h2ne]
  ring

/-- **Convex QP Global Optimality ↔ AVI (`Corollary 6.2(2)`, `quadratic.tex` §6.3)**:
For symmetric positive semidefinite `G` over any ordered field `K`, `x` minimizes `qpObjective G c`
over `P = {x' | A x' ≤ b}` if and only if `x` solves `IsAffineVISolution A b G c x`. -/
theorem convexQP_optimal_iff_avi {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    {G : Matrix (Fin d) (Fin d) K} (hSymm : G.IsSymm) (hPSD : IsMonotoneMatrix G)
    (c x : Fin d → K) :
    (A *ᵥ x ≤ b ∧ ∀ x' : Fin d → K, A *ᵥ x' ≤ b → qpObjective G c x ≤ qpObjective G c x') ↔
      IsAffineVISolution A b G c x := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun x' hx' => ?_⟩
    by_contra hneg
    have ha_neg : (G *ᵥ x + c) ⬝ᵥ (x' - x) < 0 := lt_of_not_ge hneg
    let a : K := (G *ᵥ x + c) ⬝ᵥ (x' - x)
    let q : K := (x' - x) ⬝ᵥ (G *ᵥ (x' - x))
    have hq0 : 0 ≤ q := hPSD (x' - x)
    have hq1_pos : 0 < q + 1 := by linarith
    let t : K := min 1 (-a / (q + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr ha_neg) hq1_pos)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_ratio : t ≤ -a / (q + 1) := min_le_right _ _
    have hxt_feas : A *ᵥ (x + t • (x' - x)) ≤ b := by
      intro i
      have hcomb : (A *ᵥ (x + t • (x' - x))) i = (1 - t) * (A *ᵥ x) i + t * (A *ᵥ x') i := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [hcomb]
      have h1 : (1 - t) * (A *ᵥ x) i ≤ (1 - t) * b i :=
        mul_le_mul_of_nonneg_left (hx i) (by linarith)
      have h2 : t * (A *ᵥ x') i ≤ t * b i :=
        mul_le_mul_of_nonneg_left (hx' i) ht_pos.le
      linarith
    have hopt := hmin (x + t • (x' - x)) hxt_feas
    have hdiff := qpObjective_sub_eq hSymm c x (x + t • (x' - x))
    have hstep : (x + t • (x' - x)) - x = t • (x' - x) := by simp
    rw [hstep, dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul] at hdiff
    simp only [smul_eq_mul] at hdiff
    have hnonneg : 0 ≤ t * a + (1 / 2 : K) * (t * (t * q)) := by
      dsimp [a, q]
      linarith
    have hdiv : 0 ≤ a + (1 / 2 : K) * (t * q) := by
      have : 0 ≤ t * (a + (1 / 2 : K) * (t * q)) := by linarith
      exact nonneg_of_mul_nonneg_right this ht_pos
    have htq_le : t * q ≤ -a := by
      have h1 : t * (q + 1) ≤ -a := (le_div_iff₀ hq1_pos).mp ht_le_ratio
      nlinarith
    linarith
  · rintro ⟨hx, hvi⟩
    refine ⟨hx, fun x' hx' => ?_⟩
    have hdiff := qpObjective_sub_eq hSymm c x x'
    have h1 : 0 ≤ (G *ᵥ x + c) ⬝ᵥ (x' - x) := hvi x' hx'
    have h2 : 0 ≤ (1 / 2 : K) * ((x' - x) ⬝ᵥ (G *ᵥ (x' - x))) :=
      mul_nonneg (by norm_num) (hPSD (x' - x))
    linarith

/-- **Convex QP Global Optimality ↔ KKT (`Corollary 6.2(2)`)**:
For symmetric positive semidefinite `G`, `x` minimizes `qpObjective G c` over `{x' | A x' ≤ b}`
over `K` if and only if there exists `μ : Fin m → K` satisfying `IsAVIKKTPair A b G c x μ`. -/
theorem convexQP_optimal_iff_exists_kkt {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    {G : Matrix (Fin d) (Fin d) K} (hSymm : G.IsSymm) (hPSD : IsMonotoneMatrix G)
    (c x : Fin d → K) :
    (A *ᵥ x ≤ b ∧ ∀ x' : Fin d → K, A *ᵥ x' ≤ b → qpObjective G c x ≤ qpObjective G c x') ↔
      ∃ μ : Fin m → K, IsAVIKKTPair A b G c x μ :=
  (convexQP_optimal_iff_avi A b hSymm hPSD c x).trans (avi_iff_exists_kkt A b G c x)

/-- Quadratic recession ray (`\eqref{eq:baddir}` of `quadratic.tex` §6.1):
`A d ≤ 0`, `G d = 0`, and `cᵀ d < 0`. -/
def IsQPRecessionRay {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (G : Matrix (Fin d) (Fin d) K) (c dir : Fin d → K) : Prop :=
  A *ᵥ dir ≤ 0 ∧ G *ᵥ dir = 0 ∧ c ⬝ᵥ dir < 0

/-- Along any `IsQPRecessionRay A G c dir` starting from a feasible point `x₀`, `x₀ + t • dir`
remains feasible for all `t ≥ 0` and drives `qpObjective G c` strictly below every bound `M : K`. -/
theorem qpObjective_unbounded_of_recessionRay {m d : Nat} {A : Matrix (Fin m) (Fin d) K}
    {b : Fin m → K} {G : Matrix (Fin d) (Fin d) K} (hSymm : G.IsSymm) {c x₀ dir : Fin d → K}
    (hx₀ : A *ᵥ x₀ ≤ b) (hray : IsQPRecessionRay A G c dir) (M : K) :
    ∃ x : Fin d → K, A *ᵥ x ≤ b ∧ qpObjective G c x < M := by
  rcases hray with ⟨hAd, hGd, hcd⟩
  let t : K := max 0 ((qpObjective G c x₀ - M + 1) / (-(c ⬝ᵥ dir)))
  have ht0 : 0 ≤ t := le_max_left _ _
  have hfeas : A *ᵥ (x₀ + t • dir) ≤ b := by
    intro i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    change (A *ᵥ x₀) i + t * (A *ᵥ dir) i ≤ b i
    have : t * (A *ᵥ dir) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (hAd i)
    linarith [hx₀ i]
  have hval : qpObjective G c (x₀ + t • dir) = qpObjective G c x₀ + t * (c ⬝ᵥ dir) := by
    have hdiff := qpObjective_sub_eq hSymm c x₀ (x₀ + t • dir)
    have hstep : (x₀ + t • dir) - x₀ = t • dir := by simp
    rw [hstep, Matrix.mulVec_smul, hGd, smul_zero, dotProduct_zero, mul_zero, add_zero,
      dotProduct_smul, add_dotProduct, dotProduct_comm (G *ᵥ x₀) dir,
      symm_dotProduct_mulVec_comm hSymm dir x₀, hGd, dotProduct_zero, zero_add] at hdiff
    simp only [smul_eq_mul] at hdiff
    linarith
  refine ⟨x₀ + t • dir, hfeas, ?_⟩
  rw [hval]
  have hneg_pos : 0 < -(c ⬝ᵥ dir) := neg_pos.mpr hcd
  have ht_ge : (qpObjective G c x₀ - M + 1) / (-(c ⬝ᵥ dir)) ≤ t := le_max_right _ _
  have hmul : qpObjective G c x₀ - M + 1 ≤ t * (-(c ⬝ᵥ dir)) :=
    (div_le_iff₀ hneg_pos).mp ht_ge
  linarith

/-- **Frank–Wolfe Dual-Decomposition Global Lower Bound (`quadratic.tex` §6.1)**:
Whenever `c = G *ᵥ v - Aᵀ *ᵥ μ` with `0 ≤ μ` and symmetric PSD `G`, the quadratic objective is
bounded below on `{x | A x ≤ b}` by `-(1/2) (vᵀ G v) - bᵀ μ`. -/
theorem qpObjective_lower_bound_of_decomposition {m d : Nat} {A : Matrix (Fin m) (Fin d) K}
    {b : Fin m → K} {G : Matrix (Fin d) (Fin d) K} (hSymm : G.IsSymm) (hPSD : IsMonotoneMatrix G)
    {c v : Fin d → K} {μ : Fin m → K} (hμ0 : 0 ≤ μ) (hc : c = G *ᵥ v - A.transpose *ᵥ μ)
    {x : Fin d → K} (hx : A *ᵥ x ≤ b) :
    -(1 / 2 : K) * (v ⬝ᵥ (G *ᵥ v)) - b ⬝ᵥ μ ≤ qpObjective G c x := by
  unfold qpObjective
  rw [hc, sub_dotProduct]
  have hsq :
      (x + v) ⬝ᵥ (G *ᵥ (x + v)) =
        x ⬝ᵥ (G *ᵥ x) + 2 * ((G *ᵥ v) ⬝ᵥ x) + v ⬝ᵥ (G *ᵥ v) := by
    have hcomm : v ⬝ᵥ (G *ᵥ x) = x ⬝ᵥ (G *ᵥ v) := symm_dotProduct_mulVec_comm hSymm v x
    have hgv : (G *ᵥ v) ⬝ᵥ x = x ⬝ᵥ (G *ᵥ v) := dotProduct_comm _ _
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcomm, hgv]
    ring
  have hAμ : (A.transpose *ᵥ μ) ⬝ᵥ x ≤ b ⬝ᵥ μ := by
    have htr : (A.transpose *ᵥ μ) ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ μ := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [htr]
    have : 0 ≤ (b - A *ᵥ x) ⬝ᵥ μ :=
      dotProduct_nonneg_of_nonneg (fun i => sub_nonneg.mpr (hx i)) hμ0
    rw [sub_dotProduct] at this
    linarith
  have hpsd_xv : 0 ≤ (x + v) ⬝ᵥ (G *ᵥ (x + v)) := hPSD (x + v)
  linarith

/-- **Ordered-Field Frank–Wolfe Recession-Ray Dichotomy (`quadratic.tex` §6.1, `\eqref{eq:baddir}`)**:
For any `A : Matrix (Fin m) (Fin d) K`, symmetric `G : Matrix (Fin d) (Fin d) K`, and `c : Fin d → K`
over an ordered field `K`, either there exists a recession ray `IsQPRecessionRay A G c dir` or
there exist `v : Fin d → K` and `μ : Fin m → K` (`0 ≤ μ`) with `c = G *ᵥ v - Aᵀ *ᵥ μ`. -/
theorem frank_wolfe_quadratic_alternative {m d : Nat} (A : Matrix (Fin m) (Fin d) K)
    {G : Matrix (Fin d) (Fin d) K} (hSymm : G.IsSymm) (c : Fin d → K) :
    (∃ dir : Fin d → K, IsQPRecessionRay A G c dir) ∨
      (∃ (v : Fin d → K) (μ : Fin m → K), 0 ≤ μ ∧ c = G *ᵥ v - A.transpose *ᵥ μ) := by
  let M : Matrix (Fin (m + (d + d))) (Fin d) K := Matrix.of fun r j =>
    Fin.addCases
      (fun i => A i j)
      (Fin.addCases (fun k => G k j) (fun k => -G k j))
      r
  rcases Farkas.conic_farkas_alternative M (-c) with ⟨w, hw0, hMw⟩ | ⟨dir, hMdir, hcdir⟩
  · let μ : Fin m → K := fun i => w (Fin.castAdd (d + d) i)
    let vPos : Fin d → K := fun k => w (Fin.natAdd m (Fin.castAdd d k))
    let vNeg : Fin d → K := fun k => w (Fin.natAdd m (Fin.natAdd d k))
    let v : Fin d → K := vNeg - vPos
    refine Or.inr ⟨v, μ, fun i => hw0 (Fin.castAdd (d + d) i), funext fun j => ?_⟩
    have hj := congrFun hMw j
    have hdecomp : (M.transpose *ᵥ w) j = (A.transpose *ᵥ μ) j - (G *ᵥ v) j := by
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, M, Matrix.of_apply]
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      have hGsymm (k : Fin d) : G k j = G j k := by
        have := congrFun (congrFun hSymm.eq j) k
        simpa [Matrix.transpose_apply] using this
      have hv_eq :
          (∑ k : Fin d, G k j * vPos k) + (∑ k : Fin d, -G k j * vNeg k) = -(G *ᵥ v) j := by
        simp only [Matrix.mulVec, dotProduct, v, Pi.sub_apply]
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hGsymm k]
        ring
      change (A.transpose *ᵥ μ) j +
          ((∑ k : Fin d, G k j * vPos k) + (∑ k : Fin d, -G k j * vNeg k)) =
          (A.transpose *ᵥ μ) j - (G *ᵥ v) j
      rw [hv_eq]
      ring
    rw [hdecomp, Pi.neg_apply] at hj
    change c j = (G *ᵥ v) j - (A.transpose *ᵥ μ) j
    linarith
  · refine Or.inl ⟨dir, fun i => ?_, funext fun k => ?_, ?_⟩
    · have hi := hMdir (Fin.castAdd (d + d) i)
      simpa [M, Matrix.mulVec, dotProduct] using hi
    · have h1 : (G *ᵥ dir) k ≤ 0 := by
        have := hMdir (Fin.natAdd m (Fin.castAdd d k))
        simpa [M, Matrix.mulVec, dotProduct] using this
      have h2 : -(G *ᵥ dir) k ≤ 0 := by
        have hrow := hMdir (Fin.natAdd m (Fin.natAdd d k))
        have hval : (M *ᵥ dir) (Fin.natAdd m (Fin.natAdd d k)) = -(G *ᵥ dir) k := by
          simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right,
            neg_mul, Finset.sum_neg_distrib]
        rwa [hval] at hrow
      change (G *ᵥ dir) k = 0
      linarith
    · rw [neg_dotProduct] at hcdir
      linarith

/-! ## Lorentz / Second-Order Cone Reductions (`Corollary 6.3` / `\ref{cor:lor}`) -/

/-- Algebraic single-Lorentz feasibility `A x ≤ b ∧ 0 ≤ hᵀ x + h₀ ∧ ‖F x + f₀‖₂² ≤ (hᵀ x + h₀)²`
over an ordered field `K`. -/
def SingleLorentzFeasible {m k d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (x : Fin d → K) : Prop :=
  A *ᵥ x ≤ b ∧ 0 ≤ h ⬝ᵥ x + h₀ ∧ (F *ᵥ x + f₀) ⬝ᵥ (F *ᵥ x + f₀) ≤ (h ⬝ᵥ x + h₀) ^ 2

/-- **Zero-RHS Lorentz Linear Collapse (`Corollary 6.3` proof, `quadratic.tex`)**:
On the hyperplane `hᵀ x + h₀ = 0`, the Lorentz constraint reduces to the linear equations
`A x ≤ b ∧ F x + f₀ = 0`. -/
theorem lorentz_zero_rhs_iff {m k d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    {x : Fin d → K} (hzero : h ⬝ᵥ x + h₀ = 0) :
    SingleLorentzFeasible A b F f₀ h h₀ x ↔ A *ᵥ x ≤ b ∧ F *ᵥ x + f₀ = 0 := by
  unfold SingleLorentzFeasible
  rw [hzero]
  constructor
  · rintro ⟨hx, _, hnorm⟩
    refine ⟨hx, funext fun i => ?_⟩
    have hle : ((F *ᵥ x + f₀) i) * ((F *ᵥ x + f₀) i) ≤
        ∑ j : Fin k, (F *ᵥ x + f₀) j * (F *ᵥ x + f₀) j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h0 : (F *ᵥ x + f₀) i * (F *ᵥ x + f₀) i ≤ 0 := by
      have hsq0 : (0 : K) ^ 2 = 0 := by ring
      rw [hsq0] at hnorm
      exact hle.trans hnorm
    exact mul_self_eq_zero.mp (le_antisymm h0 (mul_self_nonneg _))
  · rintro ⟨hx, hF0⟩
    refine ⟨hx, le_rfl, ?_⟩
    rw [hF0, dotProduct_zero]
    norm_num

/-- **Positive-RHS Lorentz Perspective Equivalence (`Corollary 6.3` proof, `quadratic.tex`)**:
Feasibility of `SingleLorentzFeasible A b F f₀ h h₀ x` with `0 < hᵀ x + h₀` is equivalent via
`s = (hᵀ x + h₀)⁻¹ > 0`, `y = s • x` to feasibility of the single-quadratic-inequality system
`0 < s ∧ A y ≤ s • b ∧ hᵀ y + s * h₀ = 1 ∧ ‖F y + s • f₀‖₂² ≤ 1`. -/
theorem lorentz_positive_perspective_iff {m k d : Nat} (A : Matrix (Fin m) (Fin d) K)
    (b : Fin m → K) (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K) :
    (∃ x : Fin d → K, SingleLorentzFeasible A b F f₀ h h₀ x ∧ 0 < h ⬝ᵥ x + h₀) ↔
      ∃ (y : Fin d → K) (s : K),
        0 < s ∧ A *ᵥ y ≤ s • b ∧ h ⬝ᵥ y + s * h₀ = 1 ∧
          (F *ᵥ y + s • f₀) ⬝ᵥ (F *ᵥ y + s • f₀) ≤ 1 := by
  constructor
  · rintro ⟨x, ⟨hx, _, hnorm⟩, hpos⟩
    let s : K := (h ⬝ᵥ x + h₀)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr hpos
    refine ⟨s • x, s, hs_pos, ?_, ?_, ?_⟩
    · intro i
      rw [Matrix.mulVec_smul]
      exact mul_le_mul_of_nonneg_left (hx i) hs_pos.le
    · rw [dotProduct_smul, smul_eq_mul]
      dsimp [s]
      field_simp [hpos.ne']
    · have hhom : F *ᵥ (s • x) + s • f₀ = s • (F *ᵥ x + f₀) := by
        rw [Matrix.mulVec_smul, smul_add]
      rw [hhom, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hmul : s ^ 2 * ((F *ᵥ x + f₀) ⬝ᵥ (F *ᵥ x + f₀)) ≤ s ^ 2 * (h ⬝ᵥ x + h₀) ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm (sq_nonneg s)
      have hone : s ^ 2 * (h ⬝ᵥ x + h₀) ^ 2 = 1 := by
        dsimp [s]
        field_simp [hpos.ne']
      nlinarith
  · rintro ⟨y, s, hs_pos, hAy, hnorm_eq, hquad⟩
    let x : Fin d → K := s⁻¹ • y
    have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
    have hrhs : h ⬝ᵥ x + h₀ = s⁻¹ := by
      dsimp [x]
      rw [dotProduct_smul, smul_eq_mul]
      have : h ⬝ᵥ y = 1 - s * h₀ := by linarith
      rw [this]
      field_simp [hs_pos.ne']
      ring
    refine ⟨x, ⟨?_, hrhs ▸ hsinv_pos.le, ?_⟩, hrhs ▸ hsinv_pos⟩
    · intro i
      dsimp [x]
      rw [Matrix.mulVec_smul]
      have hi := mul_le_mul_of_nonneg_left (hAy i) hsinv_pos.le
      change s⁻¹ * (A *ᵥ y) i ≤ b i
      have hb_eq : s⁻¹ * (s • b) i = b i := by
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hs_pos.ne']
      linarith
    · rw [hrhs]
      have hhom : F *ᵥ x + f₀ = s⁻¹ • (F *ᵥ y + s • f₀) := by
        dsimp [x]
        rw [Matrix.mulVec_smul, smul_add, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
      rw [hhom, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hquad (sq_nonneg s⁻¹)
      nlinarith

/-- **Ordered-Field Block-LCP Certificate Exclusion and Linear Feasibility under Frank–Wolfe
Hypotheses (`Corollary 6.2(2)` compiler invariant)**:
For symmetric positive semidefinite `G`, whenever `P = {x | A x ≤ b}` contains a feasible point `x₀`
and admits no quadratic recession ray (`¬ ∃ dir, IsQPRecessionRay A G c dir`), the block monotone
LCP `(aviBlockMatrix A G, aviBlockVec c b)` has **no** `MonotoneLCPCertificate` (and is therefore
linearly feasible over `K`). -/
theorem aviBlockLCP_no_certificate_of_feasible_no_recessionRay {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} (hSymm : G.IsSymm) (hPSD : IsMonotoneMatrix G)
    {c x₀ : Fin d → K} (hx₀ : A *ᵥ x₀ ≤ b)
    (hno_ray : ¬ ∃ dir : Fin d → K, IsQPRecessionRay A G c dir) :
    (¬ ∃ u : Fin (d + (d + m)) → K,
        MonotoneLCPCertificate (aviBlockMatrix A G) (aviBlockVec c b) u) ∧
      (∃ z : Fin (d + (d + m)) → K,
        MonotoneLCPLinearFeasible (aviBlockMatrix A G) (aviBlockVec c b) z) := by
  classical
  have hno_cert :
      ¬ ∃ u : Fin (d + (d + m)) → K,
        MonotoneLCPCertificate (aviBlockMatrix A G) (aviBlockVec c b) u := by
    rintro ⟨u, hu0, hMu, hqu⟩
    let wPos : Fin d → K := unpackPos u
    let wNeg : Fin d → K := unpackNeg u
    let ν : Fin m → K := unpackMul u
    let dir : Fin d → K := wPos - wNeg
    have hν0 (i : Fin m) : 0 ≤ ν i := hu0 (Fin.natAdd d (Fin.natAdd d i))
    have hpair (p n : Fin d → K) (lam : Fin m → K)
        (hp0 : 0 ≤ p) (hn0 : 0 ≤ n) (hlam0 : 0 ≤ lam) :
        (G *ᵥ dir - A.transpose *ᵥ ν) ⬝ᵥ (p - n) + (A *ᵥ dir) ⬝ᵥ lam ≤ 0 := by
      let v := packAVI p n lam
      have hv0 : 0 ≤ v := by
        intro r
        change 0 ≤ packAVI p n lam r
        unfold packAVI
        refine Fin.addCases (fun i => by simpa using hp0 i)
          (fun r' => Fin.addCases (fun i => by simpa using hn0 i) (fun k => by simpa using hlam0 k) r') r
      have hle : v ⬝ᵥ ((aviBlockMatrix A G).transpose *ᵥ u) ≤ 0 := by
        have hnonpos : ∀ r, v r * ((aviBlockMatrix A G).transpose *ᵥ u) r ≤ 0 := fun r =>
          mul_nonpos_of_nonneg_of_nonpos (hv0 r) (hMu r)
        exact Finset.sum_nonpos fun r _ => hnonpos r
      have hadj : v ⬝ᵥ ((aviBlockMatrix A G).transpose *ᵥ u) = u ⬝ᵥ (aviBlockMatrix A G *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      have hup : unpackPos v = p := by funext i; simp [v, packAVI, unpackPos]
      have hun : unpackNeg v = n := by funext i; simp [v, packAVI, unpackNeg]
      have hum : unpackMul v = lam := by funext k; simp [v, packAVI, unpackMul]
      rw [hadj, aviBlockMatrix_mulVec, hup, hun, hum] at hle
      conv_lhs at hle => arg 1; rw [← packAVI_eta u]
      rw [dotProduct_packAVI] at hle
      change wPos ⬝ᵥ (G *ᵥ (p - n) + A.transpose *ᵥ lam) +
          wNeg ⬝ᵥ -(G *ᵥ (p - n) + A.transpose *ᵥ lam) + ν ⬝ᵥ -(A *ᵥ (p - n)) ≤ 0 at hle
      have h1 :
          wPos ⬝ᵥ (G *ᵥ (p - n) + A.transpose *ᵥ lam) +
            wNeg ⬝ᵥ -(G *ᵥ (p - n) + A.transpose *ᵥ lam) =
            dir ⬝ᵥ (G *ᵥ (p - n)) + dir ⬝ᵥ (A.transpose *ᵥ lam) := by
        rw [dotProduct_neg, ← sub_eq_add_neg, ← sub_dotProduct, dotProduct_add]
      have h2 : dir ⬝ᵥ (G *ᵥ (p - n)) = (G *ᵥ dir) ⬝ᵥ (p - n) := by
        rw [symm_dotProduct_mulVec_comm hSymm dir (p - n), dotProduct_comm]
      have h3 : dir ⬝ᵥ (A.transpose *ᵥ lam) = (A *ᵥ dir) ⬝ᵥ lam := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have h4 : ν ⬝ᵥ -(A *ᵥ (p - n)) = -((A.transpose *ᵥ ν) ⬝ᵥ (p - n)) := by
        rw [dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [sub_dotProduct]
      linarith
    have hGdir_eq : G *ᵥ dir = A.transpose *ᵥ ν := by
      funext j
      have he0 : (0 : Fin d → K) ≤ Pi.single j (1 : K) := Pi.single_nonneg.mpr zero_le_one
      have hpos := hpair (Pi.single j 1) 0 0 he0 le_rfl le_rfl
      have hneg := hpair 0 (Pi.single j 1) 0 le_rfl he0 le_rfl
      simp only [sub_zero, zero_sub, dotProduct_zero, add_zero, dotProduct_neg,
        dotProduct_single, mul_one] at hpos hneg
      have h1 : (G *ᵥ dir) j - (A.transpose *ᵥ ν) j ≤ 0 := hpos
      have h2 : -((G *ᵥ dir) j - (A.transpose *ᵥ ν) j) ≤ 0 := hneg
      linarith
    have hAdir_le : A *ᵥ dir ≤ 0 := by
      intro k
      have he0 : (0 : Fin m → K) ≤ Pi.single k (1 : K) := Pi.single_nonneg.mpr zero_le_one
      have hk := hpair 0 0 (Pi.single k 1) le_rfl le_rfl he0
      simpa [dotProduct_single] using hk
    have hquad_le : dir ⬝ᵥ (G *ᵥ dir) ≤ 0 := by
      rw [hGdir_eq, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hAdir_le k) (hν0 k)
    have hquad0 : dir ⬝ᵥ (G *ᵥ dir) = 0 := le_antisymm hquad_le (hPSD dir)
    have hGdir0 : G *ᵥ dir = 0 := (symm_quadForm_eq_zero_iff hSymm hPSD dir).mp hquad0
    have hAν0 : A.transpose *ᵥ ν = 0 := by rw [← hGdir_eq, hGdir0]
    have hbν_nonneg : 0 ≤ b ⬝ᵥ ν := by
      have : 0 ≤ (b - A *ᵥ x₀) ⬝ᵥ ν :=
        dotProduct_nonneg_of_nonneg (fun k => sub_nonneg.mpr (hx₀ k)) hν0
      have hAxν : (A *ᵥ x₀) ⬝ᵥ ν = 0 := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAν0,
          zero_dotProduct]
      rw [sub_dotProduct, hAxν, sub_zero] at this
      exact this
    have hqu_decomp : aviBlockVec c b ⬝ᵥ u = c ⬝ᵥ dir + b ⬝ᵥ ν := by
      conv_lhs => arg 2; rw [← packAVI_eta u]
      unfold aviBlockVec
      rw [dotProduct_packAVI, neg_dotProduct]
      change c ⬝ᵥ wPos + -(c ⬝ᵥ wNeg) + b ⬝ᵥ ν = c ⬝ᵥ (wPos - wNeg) + b ⬝ᵥ ν
      rw [dotProduct_sub]
      ring
    have hcdir_neg : c ⬝ᵥ dir < 0 := by linarith
    exact hno_ray ⟨dir, hAdir_le, hGdir0, hcdir_neg⟩
  refine ⟨hno_cert, ?_⟩
  rcases monotoneLCP_linearFeasible_or_certificate (aviBlockMatrix A G) (aviBlockVec c b) with
    hfeas | ⟨u, hu, _⟩
  · exact hfeas
  · exact False.elim (hno_cert ⟨u, hu⟩)

/-! ### Closed-Polyhedron Three-Regime Single-Lorentz Reduction (`Corollary 6.3` Boundary Case) -/

/-- Closed homogenized polyhedral slice `Q = {(y, s) : 0 ≤ s ∧ A y ≤ s • b ∧ hᵀ y + s h₀ = 1}`
obtained by relaxing `s > 0` to `s ≥ 0` in `lorentz_positive_perspective_iff`. -/
def InClosedLorentzSlice {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (h : Fin d → K) (h₀ : K) (y : Fin d → K) (s : K) : Prop :=
  0 ≤ s ∧ A *ᵥ y ≤ s • b ∧ h ⬝ᵥ y + s * h₀ = 1

/-- Homogenized squared Euclidean norm `f(y, s) = ‖F y + s • f₀‖₂²` on `InClosedLorentzSlice`. -/
def lorentzSliceNormSq {k d : Nat} (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K)
    (y : Fin d → K) (s : K) : K :=
  (F *ᵥ y + s • f₀) ⬝ᵥ (F *ᵥ y + s • f₀)

private theorem inClosedLorentzSlice_convex {m d : Nat} {A : Matrix (Fin m) (Fin d) K}
    {b : Fin m → K} {h : Fin d → K} {h₀ : K}
    {y₁ y₂ : Fin d → K} {s₁ s₂ α β : K}
    (h₁ : InClosedLorentzSlice A b h h₀ y₁ s₁)
    (h₂ : InClosedLorentzSlice A b h h₀ y₂ s₂)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    InClosedLorentzSlice A b h h₀ (α • y₁ + β • y₂) (α * s₁ + β * s₂) := by
  rcases h₁ with ⟨hs₁, hAy₁, hh₁⟩
  rcases h₂ with ⟨hs₂, hAy₂, hh₂⟩
  refine ⟨by nlinarith, fun i => ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hi₁ := mul_le_mul_of_nonneg_left (hAy₁ i) hα
    have hi₂ := mul_le_mul_of_nonneg_left (hAy₂ i) hβ
    simp only [Pi.smul_apply, smul_eq_mul] at hi₁ hi₂
    linarith
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith

private theorem lorentzSliceNormSq_convex {k d : Nat} (F : Matrix (Fin k) (Fin d) K)
    (f₀ : Fin k → K) (y₁ y₂ : Fin d → K) (s₁ s₂ α β : K)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    lorentzSliceNormSq F f₀ (α • y₁ + β • y₂) (α * s₁ + β * s₂) ≤
      α * lorentzSliceNormSq F f₀ y₁ s₁ + β * lorentzSliceNormSq F f₀ y₂ s₂ := by
  unfold lorentzSliceNormSq
  let u₁ := F *ᵥ y₁ + s₁ • f₀
  let u₂ := F *ᵥ y₂ + s₂ • f₀
  have hlin : F *ᵥ (α • y₁ + β • y₂) + (α * s₁ + β * s₂) • f₀ = α • u₁ + β • u₂ := by
    funext i
    simp only [u₁, u₂, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hlin]
  have hdiff :
      α * (u₁ ⬝ᵥ u₁) + β * (u₂ ⬝ᵥ u₂) - (α • u₁ + β • u₂) ⬝ᵥ (α • u₁ + β • u₂) =
        α * β * ((u₁ - u₂) ⬝ᵥ (u₁ - u₂)) := by
    have hβ' : β = 1 - α := by linarith
    subst hβ'
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm u₂ u₁]
    ring
  have hsq_nonneg : 0 ≤ (u₁ - u₂) ⬝ᵥ (u₁ - u₂) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hprod : 0 ≤ α * β * ((u₁ - u₂) ⬝ᵥ (u₁ - u₂)) :=
    mul_nonneg (mul_nonneg hα hβ) hsq_nonneg
  linarith

/-- **Sub-Unit Minimum Interpolation (`Corollary 6.3`, Regime `min_Q f < 1`)**:
If `InClosedLorentzSlice` contains a point `(yStar, sStar)` (possibly with `sStar = 0`) with
`lorentzSliceNormSq F f₀ yStar sStar < 1` AND a strictly-positive-`s` point `(y₁, s₁)` (`0 < s₁`),
convex interpolation constructs a point `(y, s)` with `0 < s` and `lorentzSliceNormSq F f₀ y s ≤ 1`
(and hence an exact primal witness `x` for `SingleLorentzFeasible`). -/
theorem lorentz_strictly_below_one_interpolate {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {yStar y₁ : Fin d → K} {sStar s₁ : K}
    (hStar : InClosedLorentzSlice A b h h₀ yStar sStar)
    (hlt1 : lorentzSliceNormSq F f₀ yStar sStar < 1)
    (h₁ : InClosedLorentzSlice A b h h₀ y₁ s₁) (hs₁ : 0 < s₁) :
    ∃ x : Fin d → K, SingleLorentzFeasible A b F f₀ h h₀ x ∧ 0 < h ⬝ᵥ x + h₀ := by
  rw [lorentz_positive_perspective_iff]
  let vStar := lorentzSliceNormSq F f₀ yStar sStar
  let v₁ := lorentzSliceNormSq F f₀ y₁ s₁
  rcases le_or_gt v₁ 1 with hv₁_le | hv₁_gt
  · exact ⟨y₁, s₁, hs₁, h₁.2.1, h₁.2.2, hv₁_le⟩
  · have hden : 0 < v₁ - vStar := by dsimp [vStar]; linarith
    let θ : K := (1 - vStar) / (v₁ - vStar)
    have hθ_pos : 0 < θ := div_pos (by dsimp [vStar]; linarith) hden
    have hθ_lt : θ < 1 := (div_lt_one hden).mpr (by linarith)
    let α : K := 1 - θ
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hαθ : α + θ = 1 := by dsimp [α]; ring
    have hslice := inClosedLorentzSlice_convex hStar h₁ hα_pos.le hθ_pos.le hαθ
    have hconv := lorentzSliceNormSq_convex F f₀ yStar y₁ sStar s₁ α θ hα_pos.le hθ_pos.le hαθ
    have hval_eq : α * vStar + θ * v₁ = 1 := by
      dsimp [α, θ]
      field_simp [hden.ne']
      ring
    have hs_pos : 0 < α * sStar + θ * s₁ :=
      add_pos_of_nonneg_of_pos (mul_nonneg hα_pos.le hStar.1) (mul_pos hθ_pos hs₁)
    exact ⟨α • yStar + θ • y₁, α * sStar + θ * s₁, hs_pos, hslice.2.1, hslice.2.2,
      hconv.trans_eq hval_eq⟩

/-- **Boundary Image Uniqueness (`Corollary 6.3`, Regime `min_Q f = 1`)**:
When `(yStar, sStar)` minimizes `lorentzSliceNormSq F f₀` over `InClosedLorentzSlice A b h h₀` with
minimum value `1`, strict convexity of the squared Euclidean norm forces every `(y, s)` in
`InClosedLorentzSlice` with `lorentzSliceNormSq F f₀ y s ≤ 1` to share the exact image vector
`F *ᵥ y + s • f₀ = F *ᵥ yStar + sStar • f₀`. -/
theorem lorentz_boundary_unique_image {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {yStar y : Fin d → K} {sStar s : K}
    (hStar : InClosedLorentzSlice A b h h₀ yStar sStar)
    (hmin : ∀ y' s', InClosedLorentzSlice A b h h₀ y' s' →
      lorentzSliceNormSq F f₀ yStar sStar ≤ lorentzSliceNormSq F f₀ y' s')
    (hval1 : lorentzSliceNormSq F f₀ yStar sStar = 1)
    (hy : InClosedLorentzSlice A b h h₀ y s)
    (hle1 : lorentzSliceNormSq F f₀ y s ≤ 1) :
    F *ᵥ y + s • f₀ = F *ᵥ yStar + sStar • f₀ := by
  have hmid_slice :
      InClosedLorentzSlice A b h h₀
        ((1 / 2 : K) • yStar + (1 / 2 : K) • y)
        ((1 / 2 : K) * sStar + (1 / 2 : K) * s) :=
    inClosedLorentzSlice_convex hStar hy (by norm_num) (by norm_num) (by norm_num)
  have hmid_ge : 1 ≤ lorentzSliceNormSq F f₀
      ((1 / 2 : K) • yStar + (1 / 2 : K) • y)
      ((1 / 2 : K) * sStar + (1 / 2 : K) * s) :=
    calc
      1 = lorentzSliceNormSq F f₀ yStar sStar := hval1.symm
      _ ≤ _ := hmin _ _ hmid_slice
  let uStar := F *ᵥ yStar + sStar • f₀
  let u := F *ᵥ y + s • f₀
  have hmid_u :
      F *ᵥ ((1 / 2 : K) • yStar + (1 / 2 : K) • y) +
        ((1 / 2 : K) * sStar + (1 / 2 : K) * s) • f₀ =
        (1 / 2 : K) • uStar + (1 / 2 : K) • u := by
    funext i
    simp only [uStar, u, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hpara :
      ((1 / 2 : K) • uStar + (1 / 2 : K) • u) ⬝ᵥ ((1 / 2 : K) • uStar + (1 / 2 : K) • u) +
        (1 / 4 : K) * ((u - uStar) ⬝ᵥ (u - uStar)) =
        (1 / 2 : K) * (uStar ⬝ᵥ uStar) + (1 / 2 : K) * (u ⬝ᵥ u) := by
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm u uStar]
    field_simp [h2ne]
    ring
  unfold lorentzSliceNormSq at hmid_ge hval1 hle1
  rw [hmid_u] at hmid_ge
  change uStar ⬝ᵥ uStar = 1 at hval1
  change u ⬝ᵥ u ≤ 1 at hle1
  have hdiff_le0 : (u - uStar) ⬝ᵥ (u - uStar) ≤ 0 := by linarith
  funext i
  have hterm : (u - uStar) i * (u - uStar) i ≤ (u - uStar) ⬝ᵥ (u - uStar) :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h0 : (u - uStar) i = 0 :=
    mul_self_eq_zero.mp (le_antisymm (hterm.trans hdiff_le0) (mul_self_nonneg _))
  exact sub_eq_zero.mp h0

/-- **Complete Closed-Polyhedron Three-Regime Single-Lorentz Reduction (`Corollary 6.3`)**:
Given a global minimizer `(yStar, sStar)` of `lorentzSliceNormSq F f₀` on the closed polyhedron
`InClosedLorentzSlice A b h h₀` and a strictly-positive-`s` point `(y₁, s₁)` (`0 < s₁`) in that
slice, positive-RHS Lorentz feasibility holds if and only if either
`lorentzSliceNormSq F f₀ yStar sStar < 1`, or `lorentzSliceNormSq F f₀ yStar sStar = 1` and the
linear system `0 < s ∧ InClosedLorentzSlice A b h h₀ y s ∧ F y + s f₀ = F yStar + sStar f₀` is
feasible. -/
theorem lorentz_closedPolyhedron_reduction_iff {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {yStar y₁ : Fin d → K} {sStar s₁ : K}
    (hStar : InClosedLorentzSlice A b h h₀ yStar sStar)
    (hmin : ∀ y' s', InClosedLorentzSlice A b h h₀ y' s' →
      lorentzSliceNormSq F f₀ yStar sStar ≤ lorentzSliceNormSq F f₀ y' s')
    (h₁ : InClosedLorentzSlice A b h h₀ y₁ s₁) (hs₁ : 0 < s₁) :
    (∃ x : Fin d → K, SingleLorentzFeasible A b F f₀ h h₀ x ∧ 0 < h ⬝ᵥ x + h₀) ↔
      (lorentzSliceNormSq F f₀ yStar sStar < 1 ∨
        (lorentzSliceNormSq F f₀ yStar sStar = 1 ∧
          ∃ (y : Fin d → K) (s : K),
            0 < s ∧ InClosedLorentzSlice A b h h₀ y s ∧
              F *ᵥ y + s • f₀ = F *ᵥ yStar + sStar • f₀)) := by
  constructor
  · intro hfeas
    obtain ⟨y, s, hs_pos, hAy, hh, hquad⟩ :=
      (lorentz_positive_perspective_iff A b F f₀ h h₀).mp hfeas
    have hy_slice : InClosedLorentzSlice A b h h₀ y s := ⟨hs_pos.le, hAy, hh⟩
    have hStar_le1 : lorentzSliceNormSq F f₀ yStar sStar ≤ 1 :=
      (hmin y s hy_slice).trans hquad
    rcases lt_or_eq_of_le hStar_le1 with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, y, s, hs_pos, hy_slice,
        lorentz_boundary_unique_image hStar hmin heq hy_slice hquad⟩
  · rintro (hlt | ⟨heq, y, s, hs_pos, hy_slice, himg⟩)
    · exact lorentz_strictly_below_one_interpolate hStar hlt h₁ hs₁
    · rw [lorentz_positive_perspective_iff]
      refine ⟨y, s, hs_pos, hy_slice.2.1, hy_slice.2.2, ?_⟩
      change lorentzSliceNormSq F f₀ y s ≤ 1
      unfold lorentzSliceNormSq at heq ⊢
      rw [himg, heq]

end OrderedField

/-! ## Radical Witness Necessity for Two Proportional-Hessian Lorentz Constraints -/

/-- Two-constraint proportional-Hessian Lorentz system `‖(2 x, 1)‖₂ ≤ 3` and `‖(1, 1)‖₂ ≤ x`
from the closing remark of Section 6.3 (`quadratic.tex`, line 446). -/
def TwoLorentzRadicalExample {K : Type*} [Field K] [LinearOrder K] (x : K) : Prop :=
  (2 * x) ^ 2 + 1 ^ 2 ≤ 3 ^ 2 ∧ 0 ≤ x ∧ 1 ^ 2 + 1 ^ 2 ≤ x ^ 2

/-- Over any ordered field `K`, `TwoLorentzRadicalExample x` is equivalent to `0 ≤ x ∧ x^2 = 2`. -/
theorem twoLorentzRadicalExample_iff_sq_eq_two {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x : K) :
    TwoLorentzRadicalExample x ↔ 0 ≤ x ∧ x ^ 2 = 2 := by
  unfold TwoLorentzRadicalExample
  constructor
  · rintro ⟨h1, hx0, h2⟩
    exact ⟨hx0, by linarith⟩
  · rintro ⟨hx0, hsq⟩
    exact ⟨by linarith, hx0, by linarith⟩

/-- Over `ℝ`, `TwoLorentzRadicalExample x` holds if and only if `x = √2`. -/
theorem twoLorentz_real_iff_eq_sqrt_two (x : ℝ) :
    TwoLorentzRadicalExample x ↔ x = Real.sqrt 2 := by
  rw [twoLorentzRadicalExample_iff_sq_eq_two]
  have hsqrt0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hx0, hsq⟩
    have hfac : (x - Real.sqrt 2) * (x + Real.sqrt 2) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · linarith
    · have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  · rintro rfl
    exact ⟨hsqrt0, hsq2⟩

/-- Over `ℚ`, `TwoLorentzRadicalExample` is infeasible: no rational witness exists, proving that
quadratic radical witnesses `a + b √d` in Corollary 6.3 (`\ref{cor:lor}`) are strictly necessary
when multiple proportional-Hessian Lorentz constraints are present. -/
theorem twoLorentz_no_rational_witness :
    ¬ ∃ x : ℚ, TwoLorentzRadicalExample x := by
  rintro ⟨x, hx⟩
  rw [twoLorentzRadicalExample_iff_sq_eq_two] at hx
  have hsq : x ^ 2 = 2 := hx.2
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hrat : (x.num : ℚ) ^ 2 = 2 * (x.den : ℚ) ^ 2 := by
    have h1 : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    calc
      (x.num : ℚ) ^ 2 = (x * (x.den : ℚ)) ^ 2 := by rw [h1]
      _ = x ^ 2 * (x.den : ℚ) ^ 2 := by ring
      _ = 2 * (x.den : ℚ) ^ 2 := by rw [hsq]
  have hint : x.num ^ 2 = 2 * (x.den : ℤ) ^ 2 := by
    exact_mod_cast hrat
  have hnat : x.num.natAbs ^ 2 = 2 * x.den ^ 2 := by
    have habs := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using habs
  have hdvd_num : 2 ∣ x.num.natAbs :=
    Nat.prime_two.dvd_of_dvd_pow ⟨x.den ^ 2, hnat⟩
  have ⟨k, hk⟩ := hdvd_num
  have hden_eq : x.den ^ 2 = 2 * k ^ 2 := by
    rw [hk] at hnat
    nlinarith
  have hdvd_den : 2 ∣ x.den :=
    Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hden_eq⟩
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hdvd_num hdvd_den x.reduced

end TruthMines.StronglyPolynomialConvexOptimization
