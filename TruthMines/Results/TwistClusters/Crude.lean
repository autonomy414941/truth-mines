module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistClusters.Mollifier
public import TruthMines.Results.TwistClusters.Sieve
public import TruthMines.Results.HybridDensity.Reflection

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (height_add)

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # A polynomial bound used away from the central heights -/

open HybridDensity.LogFree

variable {d : ℕ} {F : Family d} {x : Twist} {Q τ t : ℝ}

private theorem right_growth (hf : F.Admissible) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ x ∈ F.twists, ∀ z : ℂ, 1/8 ≤ z.re →
      ‖F.L x z‖ ≤ H * ((x.q:ℝ) * (1+|z.im|)) ^ (2*d) := by
  obtain ⟨B,hB,hg,_⟩ := hf.strip_bound
  refine ⟨max B (weightTwo F.a),hB.trans (le_max_left _ _),fun x hx z hz => ?_⟩
  rcases le_total z.re 4 with h|h
  · exact (hg x hx z hz h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact (hf.right_upper hx (by linarith : 2 ≤ z.re)).trans
    ((le_mul_of_one_le_right (weightTwo_nonneg _) (one_le_pow₀ (twist_height_ge_one _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

theorem height_crude (hτ : 0 ≤ τ) (hQ : 2 ≤ Q) (ht : |t| ≤ Q^τ)
    (hq : (x.q : ℝ) ≤ Q) (y : ℝ) :
    (x.q:ℝ) * (1+|y|) ≤ 2 * Q^(1+τ) * (1+|y-t|) := by
  have hp : 0 < Q := by linarith
  have he : 1+|y| ≤ (1+|t|)*(1+|y-t|) := by simpa using height_add t (y-t)
  have ht' : 1+|t| ≤ 2*Q^τ := by linarith [Real.one_le_rpow (by linarith : 1 ≤ Q) hτ]
  rw [Real.rpow_add hp,Real.rpow_one]
  refine (mul_le_mul hq he (by positivity) hp.le).trans ?_
  rw [← mul_assoc,show 2*(Q*Q^τ) = Q*(2*Q^τ) by ring]
  gcongr

def expense (d : ℕ) (P : Cutoff) (τ : ℝ) : ℝ :=
  (1+τ) * (↑(2*d):ℝ) + P.b * 2

theorem expense_nonneg (d : ℕ) (P : Cutoff) (hτ : 0 ≤ τ) :
    0 ≤ expense d P τ := by
  have := P.pos.trans P.lt
  unfold expense; positivity

def Crude (F : Family d) (P : Cutoff) (τ C : ℝ) : Prop :=
  ∀ Q : ℝ, 2 ≤ Q → ∀ t : ℝ, |t| ≤ Q^τ → ∀ S : Finset Twist, Budget F S Q →
    ∀ z : ℂ, 1/8 ≤ z.re → ∀ u : ℝ, ‖vec S (fun i => G F P Q u i z)‖ ≤
      C * Q * Q ^ expense d P τ * (1+|z.im-t|)^(2*d)

theorem crude (hf : F.Admissible) (P : Cutoff) (hτ : 0 ≤ τ) :
    ∃ C : ℝ, 1 ≤ C ∧ Crude F P τ C := by
  obtain ⟨H,hH,hg⟩ := right_growth hf
  have hp : 0 < H := by linarith
  have hw := weightTwo_nonneg F.b
  let C := H * 2^(2*d) * weightTwo F.b
  refine ⟨max 1 C,le_max_left _ _,fun Q hQ t ht S hb z hz u => ?_⟩
  have hq : 0 < Q := by linarith
  have hc : 0 ≤ C := by unfold C; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le) (by positivity)) (by positivity))
  rw [show C * Q * Q ^ expense d P τ * (1+|z.im-t|)^(2*d) =
     Q * (C * Q ^ expense d P τ * (1+|z.im-t|)^(2*d)) by ring]
  apply vec_const_le (by positivity) hq.le (hb.card hq.le)
  intro i hi
  have hi' := (hg i (hb i hi).1 z hz).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (height_crude hτ hQ ht (hb i hi).2 z.im) (2*d)) hp.le)
  rw [G,Pi.mul_apply,norm_mul]
  refine (mul_le_mul hi' (M_bound hf P (by linarith : 1 < Q) u i (s := z) (by linarith))
    (norm_nonneg _) (by positivity)).trans ?_
  unfold expense C
  rw [Real.rpow_add hq ((1+τ) * (↑(2*d):ℝ)) (P.b * 2),Real.rpow_mul_natCast hq.le,Real.rpow_mul hq.le P.b,Real.rpow_ofNat,
    mul_pow,mul_pow]
  exact le_of_eq (by ring)

end TruthMines.Results.TwistClusters
