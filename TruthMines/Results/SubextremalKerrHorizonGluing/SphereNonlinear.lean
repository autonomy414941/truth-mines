module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereSubstitution
public import TruthMines.Results.SubextremalKerrHorizonGluing.SeparatedDerivative

/-!
# Differentiability of pointwise nonlinearities in Sobolev spaces
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Superposition


variable {s : ℕ} {I : Type} [Fintype I] [DecidableEq I] {F : (I → ℝ) → ℝ}
    (hs : 5 ≤ s) (hF : ContDiff ℝ smoothOrder F)

def derivative (u : I → SphereH s) : (I → SphereH s) →L[ℝ] SphereH s :=
  ∑ i, (sphereMulCLM s (by omega) (lift hs (coordinate_smooth hF i) u)).comp
    (ContinuousLinearMap.proj i)

lemma continuous_derivative : Continuous (derivative hs hF) := by
  apply continuous_finsetSum
  intro i _
  have hc := continuous_lift hs (coordinate_smooth hF i)
  fun_prop

def evalTuple (h : 2 ≤ s) (b : Bool) (p : Pt2) :
    (I → SphereH s) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i => (eval h b p).comp (ContinuousLinearMap.proj i)

lemma eval_derivative (u : I → SphereH s) (b : Bool) (p : Pt2) :
    let A := evalTuple (I := I) (s := s) (by omega) b p
    (eval (by omega) b p).comp (derivative hs hF u) = (fderiv ℝ F (A u)).comp A := by
  intro A
  ext v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, differential]
  simp only [derivative, sum_apply, map_sum, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_apply, evalChartH_sphereMulCLM, ← eval_apply, eval_lift, ← eval_apply]
  rfl

theorem strict_lift (u : I → SphereH s) :
    HasStrictFDerivAt (lift hs hF) (derivative hs hF u) u := by
  let e : Bool × Pt2 → SphereH s →L[ℝ] ℝ := fun i => eval (by omega) i.1 i.2
  apply Parametric.strict_of_eval e
    (fun h => eval_ext (by omega) fun b p => h (b,p)) (continuous_derivative hs hF)
  rintro x ⟨b,p⟩
  dsimp only [e]
  let A := evalTuple (I := I) (s := s) (by omega) b p
  simp only [eval_lift, eval_derivative]
  exact ((hF.differentiable (by simp [smoothOrder]) (A x)).hasFDerivAt).comp x A.hasFDerivAt

/-- Pointwise evaluation of a smooth finite-dimensional function is smooth on
spherical Sobolev sections of any fixed order at least five. -/
theorem smooth_lift : ContDiff ℝ smoothOrder (lift hs hF) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (continuous_lift hs hF)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨derivative hs hF, ?_, fun u => (strict_lift hs hF u).hasFDerivAt⟩
    apply ContDiff.sum
    intro i _
    have hf := ih (coordinate_smooth hF i)
    exact ((sphereMulCLM s (by omega)).contDiff.comp hf).clm_comp
      (contDiff_const (c := (ContinuousLinearMap.proj i : (I → SphereH s) →L[ℝ] SphereH s)))

end TruthMines.SubextremalKerrHorizonGluing.Superposition
