module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TruthMines.Core.Geometry.Hodge.ChernWeil.SmoothForm

/-!
# Genuine smooth de Rham cohomology with complex coefficients

Use the actual exterior derivative on tangent-space differential forms.
Square-zero makes the image of the preceding derivative a subspace of
the closed forms. The cohomology is the corresponding module quotient.
-/

namespace TruthMines.Core.Geometry.Hodge

open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

@[expose] public section

/-- The exterior derivative as a real-linear map on genuine smooth forms. -/
def SmoothForm.exteriorDerivativeLinear (k : ℕ) : SmoothForm E M k →ₗ[ℝ] SmoothForm E M (k + 1) where
  toFun := SmoothForm.exteriorDerivative
  map_add' alpha beta := by
    apply SmoothForm.ext
    funext x
    let y := chartAt E x x
    have hy : y ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
    have ha := (alpha.contDiffAt_chartForm x hy).differentiableAt (by simp)
    have hb := (beta.contDiffAt_chartForm x hy).differentiableAt (by simp)
    have hc : chartForm (alpha.field + beta.field) x =
        chartForm alpha.field x + chartForm beta.field x :=
      (chartFormLinear x).map_add alpha.field beta.field
    let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x : M → E) x
    change (extDeriv (chartForm (alpha.field + beta.field) x) y).compContinuousLinearMap L =
      (extDeriv (chartForm alpha.field x) y).compContinuousLinearMap L +
        (extDeriv (chartForm beta.field x) y).compContinuousLinearMap L
    rw [hc, extDeriv_add ha hb]
    exact ContinuousAlternatingMap.ext (fun _ => rfl)
  map_smul' c alpha := by
    apply SmoothForm.ext
    funext x
    let y := chartAt E x x
    have hc : chartForm (c • alpha.field) x = c • chartForm alpha.field x := by
      simpa only [chartFormLinear_apply] using (chartFormLinear x).map_smul c alpha.field
    let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x : M → E) x
    change (extDeriv (chartForm (c • alpha.field) x) y).compContinuousLinearMap L =
      c • (extDeriv (chartForm alpha.field x) y).compContinuousLinearMap L
    rw [hc, extDeriv_smul]
    exact ContinuousAlternatingMap.ext (fun _ => rfl)

@[simp]
theorem SmoothForm.exteriorDerivativeLinear_apply {k : ℕ} (alpha : SmoothForm E M k) :
    exteriorDerivativeLinear k alpha = alpha.exteriorDerivative :=
  rfl

/-- The kernel of the actual exterior derivative. -/
def closedForms (k : ℕ) : Submodule ℝ (SmoothForm E M k) :=
  LinearMap.ker (SmoothForm.exteriorDerivativeLinear k)

/-- The exterior derivative, with target restricted to closed forms. -/
def exteriorDerivativeToClosed (k : ℕ) :
    SmoothForm E M k →ₗ[ℝ] ↥(closedForms (E := E) (M := M) (k + 1)) :=
  (SmoothForm.exteriorDerivativeLinear k).codRestrict _ (fun alpha =>
    LinearMap.mem_ker.mpr (SmoothForm.ext alpha.exteriorDerivative_exteriorDerivative))

local instance closedFormsAddCommGroup (k : ℕ) :
    AddCommGroup ↥(closedForms (E := E) (M := M) k) :=
  Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M k)
    (closedForms (E := E) (M := M) k)

/-- Exact zero-forms are zero; exact positive-degree forms are the image of
the preceding exterior derivative in the closed forms. -/
def exactForms : (k : ℕ) → Submodule ℝ ↥(closedForms (E := E) (M := M) k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (exteriorDerivativeToClosed k)

/-- Genuine smooth de Rham cohomology with complex-valued differential forms. -/
abbrev SmoothDeRhamCohomology (k : ℕ) : Type _ := by
  exact (↥(closedForms (E := E) (M := M) k)) ⧸ exactForms (E := E) (M := M) k

/-- The canonical additive group of the native cohomology quotient. -/
@[instance_reducible] instance smoothDeRhamAddCommGroup (k : ℕ) :
    AddCommGroup (SmoothDeRhamCohomology (E := E) (M := M) k) :=
  Submodule.Quotient.addCommGroup (exactForms (E := E) (M := M) k)

/-- The de Rham class represented by a closed form. -/
def deRhamClass {k : ℕ} (alpha : ↥(closedForms (E := E) (M := M) k)) :
    SmoothDeRhamCohomology (E := E) (M := M) k := by
  exact Submodule.Quotient.mk (p := exactForms (E := E) (M := M) k) alpha

/-- Taking the quotient class preserves addition. -/
theorem deRhamClass_add {k : ℕ} (a b : ↥(closedForms (E := E) (M := M) k)) :
    deRhamClass (a + b) = deRhamClass a + deRhamClass b :=
  Submodule.Quotient.mk_add (p := exactForms (E := E) (M := M) k)

/-- The zero form represents the zero class. -/
theorem deRhamClass_zero (k : ℕ) :
    deRhamClass (0 : ↥(closedForms (E := E) (M := M) k)) = 0 :=
  Submodule.Quotient.mk_zero (p := exactForms (E := E) (M := M) k)

/-- Two closed forms represent the same class precisely when their difference
is exact, in the actual quotient by the image of the exterior derivative. -/
theorem deRhamClass_eq_iff {k : ℕ} (alpha beta : ↥(closedForms (E := E) (M := M) k)) :
    deRhamClass alpha = deRhamClass beta ↔ alpha - beta ∈ exactForms (E := E) (M := M) k := by
  exact Submodule.Quotient.eq (exactForms (E := E) (M := M) k)

end

end

end TruthMines.Core.Geometry.Hodge
