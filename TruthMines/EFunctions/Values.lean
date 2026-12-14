module

public import TruthMines.EFunctions.Rescale
public import TruthMines.EFunctions.Field
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint

/-!
# The field of strict E-values at algebraic arguments

Every generator is a linear combination over the algebraic numbers of
values with rational Taylor coefficients. We also prove convergence of
the defining series, without assumptions on the given scalar equation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Core.NumberTheory.Transcendence PowerSeries NumberField Finset

/-- Adjoin all rational Taylor E-values to the algebraic numbers. -/
def eExtension : IntermediateField qbar ℂ := IntermediateField.adjoin qbar eValues

theorem extension_le : eExtension.restrictScalars ℚ ≤ eField.acl := by
  rw [eExtension,IntermediateField.restrictScalars_adjoin_eq_sup]
  apply sup_le _ (IntermediateField.le_acl eField)
  intro z hz
  exact IntermediateField.mem_acl.mpr ((mem_algebraicClosure_iff.mp hz).tower_top eField)

variable {K : Type} [Field K] [NumberField K] {f : PowerSeries K}

def evalAt (σ : K →ₐ[ℚ] ℂ) (f : PowerSeries K) (a : K) :=
  ∑' n : ℕ, σ (coeff n f) * (σ a)^n

lemma IsStrict.sum (h : IsStrict f) (σ : K →ₐ[ℚ] ℂ) (a : K) :
    HasSum (fun n : ℕ => σ (coeff n f) * (σ a)^n)
      (∑ i, value (project ((integralBasis K).coord i) (rescale a f)) * σ (integralBasis K i)) := by
  let B := integralBasis K
  let g (i : BasisIndex K) := project (B.coord i) (rescale a f)
  have he (n : ℕ) : σ (coeff n f) * (σ a)^n =
      ∑ i, (↑(coeff n (g i)) : ℂ) * σ (B i) := by
    have hc := congrArg σ (B.sum_repr (coeff n (rescale a f)))
    rw [map_sum] at hc
    rw [← map_pow σ,← map_mul σ,mul_comm,← coeff_rescale]
    refine hc.symm.trans (sum_congr rfl fun i _ => ?_)
    rw [Algebra.smul_def,map_mul,AlgHom.commutes]
    simp only [g,coeff_project,Module.Basis.coord_apply]
    rfl
  simp_rw [he]
  exact hasSum_sum (fun i _ => ((h.rescaled a).coord i).1.hasSum.mul_right (σ (B i)))

theorem IsStrict.hasSum (h : IsStrict f) (σ : K →ₐ[ℚ] ℂ) (a : K) :
    HasSum (fun n : ℕ => σ (coeff n f) * (σ a)^n) (evalAt σ f a) :=
  (h.sum σ a).summable.hasSum

theorem IsStrict.mem (h : IsStrict f) (σ : K →ₐ[ℚ] ℂ) (a : K) :
    evalAt σ f a ∈ eExtension := by
  rw [(h.hasSum σ a).unique (h.sum σ a)]
  refine eExtension.sum_mem fun i _ => eExtension.mul_mem
    (IntermediateField.subset_adjoin _ _ ⟨_,(h.rescaled a).coord i,rfl⟩) ?_
  have hi : σ (integralBasis K i) ∈ qbar := mem_algebraicClosure_iff.mpr
    (IsAlgebraic.algHom σ (Algebra.IsAlgebraic.isAlgebraic _))
  exact eExtension.algebraMap_mem (⟨_,hi⟩ : qbar)

end TruthMines.EFunctions
