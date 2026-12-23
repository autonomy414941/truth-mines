module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation.Statement
public import Mathlib.Analysis.InnerProductSpace.Reproducing

/-!
# Positivity of the Euclidean kernel

Delete the earliest time b. The interaction between its vector and
the remaining sum depends only on the latter propagated back to b.
Completing the square yields a bound for propagation to any earlier
time a. This proves positivity without a generator or spectral
resolution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {C : ℝ≥0 → H →L[ℂ] H}

namespace HermitianFlow

variable (h : HermitianFlow C)

include h in
theorem symmetric (t : ℝ≥0) (x y : H) :
    inner ℂ (C t x) y = inner ℂ x (C t y) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (h.selfAdjoint t) x y

private theorem nndist_split {a b t : ℝ} (h₁ : a ≤ b) (h₂ : b ≤ t) :
    nndist a t = nndist a b + nndist b t := by
  apply NNReal.eq
  simp only [NNReal.coe_add, coe_nndist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₁),
    abs_of_nonpos (sub_nonpos.mpr h₂), abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
  ring

include h in
private theorem earliest (v : ℝ → H) {b : ℝ} {s : Finset ℝ} (hb : b ∉ s)
    (hlt : ∀ t ∈ s, b < t) {a : ℝ} (hab : a ≤ b) :
    (∑ t ∈ insert b s, C (nndist a t) (v t)) =
      C (nndist a b) (v b + ∑ t ∈ s, C (nndist b t) (v t)) := by
  rw [Finset.sum_insert hb, map_add, map_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun t ht => ?_)
  rw [nndist_split hab (hlt t ht).le, h.add]

include h in
private theorem cross (v : ℝ → H) (b : ℝ) (s : Finset ℝ) :
    (∑ t ∈ s, inner ℂ (C (nndist t b) (v b)) (v t)) =
      inner ℂ (v b) (∑ t ∈ s, C (nndist b t) (v t)) := by
  rw [inner_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [nndist_comm, h.symmetric]

include h in
private theorem energy (v : ℝ → H) (s : Finset ℝ) :
    ∀ a : ℝ, (∀ t ∈ s, a ≤ t) →
    ‖∑ t ∈ s, C (nndist a t) (v t)‖ ^ 2 ≤
      (∑ t ∈ s, ∑ u ∈ s, inner ℂ (C (nndist u t) (v t)) (v u)).re := by
  classical
  refine Finset.induction_on_min s (by simp) ?_
  intro b s hlt ih a ha
  have hb : b ∉ s := fun h => lt_irrefl b (hlt b h)
  have hi := ih b fun t ht => (hlt t ht).le
  rw [h.earliest v hb hlt (ha b (Finset.mem_insert_self _ _))]
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.contractive _ _) 2).trans ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right]
  rw [Finset.sum_insert hb]
  simp_rw [Finset.sum_insert hb]
  rw [Finset.sum_add_distrib, nndist_self, h.zero, h.cross, ← sum_inner]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)] at hi
  have hre (z : ℂ) : RCLike.re z = z.re := rfl
  simp only [hre, Complex.add_re] at hi ⊢
  linarith only [hi]

/-- Translation-invariant kernel with time argument equal to the Euclidean distance. -/
def kernel (C : ℝ≥0 → H →L[ℂ] H) : Matrix ℝ ℝ (H →L[ℂ] H) :=
  Matrix.of fun s t => C (nndist s t)

include h in
theorem kernel_positive : (kernel C).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  constructor
  · unfold Matrix.IsHermitian
    ext i j : 1
    rw [Matrix.conjTranspose_apply]
    change star (C (nndist j i)) = C (nndist i j)
    rw [nndist_comm, (h.selfAdjoint _).star_eq]
  · intro f
    obtain ⟨a, ha⟩ := f.support.bddBelow
    exact (sq_nonneg _).trans (h.energy f f.support a fun t ht => ha ht)

end HermitianFlow

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation
