module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroOperators
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Exact essential norm of a time-zero observable -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroRepresentation

open MeasureTheory
open scoped ComplexConjugate

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {μ : Measure X} [IsFiniteMeasure μ] {θ : C(X,X)}
  {A : StarSubalgebra ℂ C(X,ℂ)} {V : Submodule ℂ C(X,ℂ)} {q : V →ₗ[ℂ] H}

namespace IsSliceDatum

variable (D : IsSliceDatum μ θ A V q)

def boundaryState (a : A) : V := D.raw a ⟨1,D.unit⟩

omit [CompactSpace X] [BorelSpace X] [CompleteSpace H] [IsFiniteMeasure μ] in
theorem boundaryState_val (a : A) : (D.boundaryState a).val = a.val := mul_one a.val

omit [CompactSpace X] [BorelSpace X] [CompleteSpace H] [IsFiniteMeasure μ] in
theorem boundaryState_norm (a : A) :
    ‖q (D.boundaryState a)‖^2 = ∫ x, ‖a.val x‖^2 ∂μ := by
  have h : inner ℂ (q (D.boundaryState a)) (q (D.boundaryState a)) =
      ((∫ x, ‖a.val x‖^2 ∂μ : ℝ):ℂ) := by
    calc
      _ = ∫ x, ((‖a.val x‖^2 : ℝ):ℂ) ∂μ := by
        rw [D.gram]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        rw [D.boundaryState_val]
        change star (a.val (θ x))*a.val x = ((‖a.val x‖^2 : ℝ):ℂ)
        rw [D.fixes a x]
        simpa using Complex.conj_mul' (a.val x)
      _ = _ := integral_ofReal
  have h' : (inner ℂ (q (D.boundaryState a)) (q (D.boundaryState a))).re =
      ‖q (D.boundaryState a)‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  exact h'.symm.trans (congrArg Complex.re h)

private def excess (C : ℝ) : C(ℂ,ℂ) := ⟨fun z => ((max 0 (‖z‖-C):ℝ):ℂ),by fun_prop⟩

/-- The full Hilbert-space operator bound detects every positive-measure
violation, without a support, faithfulness or Markov assumption. -/
theorem ae_norm_le_of_operator (f : A) (C : ℝ) (hC : 0 ≤ C) (hop : ‖D.operator f‖ ≤ C) :
    ∀ᵐ x ∂μ, ‖f.val x‖ ≤ C := by
  let g : A := ⟨(excess C).comp f.val,D.functional f (excess C)⟩
  have hg (x : X) : ‖g.val x‖ = max 0 (‖f.val x‖-C) := by
    change ‖((max 0 (‖f.val x‖-C):ℝ):ℂ)‖=_
    simp [Real.norm_eq_abs,abs_of_nonneg (le_max_left 0 (‖f.val x‖-C))]
  have hv : D.raw f (D.boundaryState g) = D.boundaryState (f*g) := by
    apply Subtype.ext
    change f.val*(D.boundaryState g).val = (D.boundaryState (f*g)).val
    rw [D.boundaryState_val,D.boundaryState_val]
    rfl
  have hb : ‖q (D.boundaryState (f*g))‖ ≤ C*‖q (D.boundaryState g)‖ := by
    rw [← hv,← D.operator_q]
    exact ((D.operator f).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hb
  rw [mul_pow,D.boundaryState_norm,D.boundaryState_norm] at hs
  let e := fun x => (‖f.val x‖^2-C^2)*‖g.val x‖^2
  have hc : Continuous e := by dsimp [e]; fun_prop
  have he (x : X) : 0 ≤ e x := by
    by_cases hx : ‖f.val x‖ ≤ C
    · simp [e,hg,max_eq_left (sub_nonpos.mpr hx)]
    · exact mul_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hC (norm_nonneg _)).mpr (le_of_lt (lt_of_not_ge hx)))) (sq_nonneg _)
  have hcont (F : X → ℝ) (hF : Continuous F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : (∫ x, e x ∂μ) ≤ 0 := by
    calc
      _ = (∫ x, ‖(f*g).val x‖^2 ∂μ) - C^2*(∫ x, ‖g.val x‖^2 ∂μ) := by
        rw [← integral_const_mul,← integral_sub (hcont _ (by fun_prop)) (hcont _ (by fun_prop))]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        change (‖f.val x‖^2-C^2)*‖g.val x‖^2 = ‖f.val x*g.val x‖^2-C^2*‖g.val x‖^2
        rw [norm_mul]
        ring
      _ ≤ 0 := sub_nonpos.mpr hs
  have hz := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall he)
      (hcont e hc)).mp (le_antisymm hle (integral_nonneg he))
  filter_upwards [hz] with x hx
  by_contra hn
  have hlt : C < ‖f.val x‖ := lt_of_not_ge hn
  have hsq : 0 < ‖f.val x‖^2-C^2 := sub_pos.mpr ((sq_lt_sq₀ hC (norm_nonneg _)).mpr hlt)
  have hp : 0 < ‖g.val x‖ := by rw [hg,max_eq_right (sub_nonneg.mpr hlt.le)]; linarith
  exact (ne_of_gt (mul_pos hsq (sq_pos_of_pos hp))) hx

end IsSliceDatum

/-- The continuous time-zero part of Jorgensen-Neeb-Olafsson, Lemma 3.16:
there is one representation, and its norm is exactly the essential supremum. -/
theorem boundary_observable_representation (D : IsSliceDatum μ θ A V q) :
    ∃! π : A →⋆ₐ[ℂ] (H →L[ℂ] H), IsBoundaryRepresentation D π := by
  refine ⟨D.representation,⟨D.operator_q,fun f C hC =>
    ⟨D.ae_norm_le_of_operator f C hC,D.operator_norm_le f C hC⟩⟩,?_⟩
  intro π hp
  apply DFunLike.ext π D.representation
  intro f
  exact D.ext_on_tests (fun v => (hp.1 f v).trans (D.operator_q f v).symm)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroRepresentation
