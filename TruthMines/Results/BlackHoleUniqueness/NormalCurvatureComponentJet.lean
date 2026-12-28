module

public import TruthMines.Results.BlackHoleUniqueness.NormalCurvatureTwoForms
public import TruthMines.Core.Geometry.Lorentzian.ScalarFirstJet
/-! # First jets of genuine curvature components on normal vector arguments -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
namespace TruthMines.BlackHoleUniqueness.NormalCurvature
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
variable (g : PseudoRiemannianMetric I₄ M)
  (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
  (hg : g.Compatible D) (ht : D.torsion = 0)
local notation "W" => loweredRiemann g D (leviCivita_contMDiffOn g D hg ht) ht
variable {p : M}

/-- Differentiable fields give a differentiable scalar evaluation of the true curvature. -/
theorem component_differentiable (X Y Z V : Fld) (hX : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (X q)) p) (hY : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Y q)) p) (hZ : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Z q)) p) (hV : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (V q)) p) :
    MDifferentiableAt I₄ 𝓘(ℝ,ℝ) (fun q => (W q).eval (X q) (Y q) (Z q) (V q)) p := by
  let R := riemannOnFields D (leviCivita_contMDiffOn g D hg ht) ht X Y Z
  have hR : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (R q)) p := riemannOnFields_mdifferentiableAt g D hg ht (chartAt Vec4 p)
    (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source Vec4 p) X Y Z hX hY hZ
  exact g.pairField_mdifferentiableAt R V p hR hV

/-- Normal extensions with the same values give the same genuine scalar first jet. -/
theorem component_same (X Y Z V X' Y' Z' V' : Fld)
    (dX : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (X q)) p) (dY : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Y q)) p) (dZ : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Z q)) p) (dV : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (V q)) p)
    (dX' : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (X' q)) p) (dY' : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Y' q)) p) (dZ' : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Z' q)) p) (dV' : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (V' q)) p)
    (zX : D X p = 0) (zY : D Y p = 0) (zZ : D Z p = 0) (zV : D V p = 0)
    (zX' : D X' p = 0) (zY' : D Y' p = 0) (zZ' : D Z' p = 0) (zV' : D V' p = 0)
    (eX : X p = X' p) (eY : Y p = Y' p) (eZ : Z p = Z' p) (eV : V p = V' p) :
    ScalarFirstJet.Same I₄ p
      (fun q => (W q).eval (X q) (Y q) (Z q) (V q))
      (fun q => (W q).eval (X' q) (Y' q) (Z' q) (V' q)) := by
  refine ⟨component_differentiable g D hg ht X Y Z V dX dY dZ dV,
    component_differentiable g D hg ht X' Y' Z' V' dX' dY' dZ' dV',by simp only [eX,eY,eZ,eV],?_⟩
  let reg := leviCivita_contMDiffOn g D hg ht
  let c := chartAt Vec4 p
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source Vec4 p
  have gr := riemannOnFields_mdifferentiableAt g D hg ht c hc hp
  let Q := fun A B C => covariantCurvatureEndomorphism D reg ht A B C p
  have Qe : Q X Y Z = Q X' Y' Z' := calc
    _ = Q X' Y Z := (covariantCurvatureEndomorphism_tensorial_first D reg ht gr Y Z dY dZ).pointwise dX dX' eX
    _ = Q X' Y' Z := (covariantCurvatureEndomorphism_tensorial_second D reg ht gr X' Z dX' dZ).pointwise dY dY' eY
    _ = _ := (covariantCurvatureEndomorphism_tensorial_third D reg ht gr X' Y' dX' dY').pointwise dZ dZ' eZ
  intro t
  change (show ℝ from mfderiv I₄ 𝓘(ℝ,ℝ) _ p t) = (show ℝ from mfderiv I₄ 𝓘(ℝ,ℝ) _ p t)
  have a := lowered_firstJet g D hg ht c hc hp X Y Z V dX dY dZ dV zX zY zZ zV t
  have b := lowered_firstJet g D hg ht c hc hp X' Y' Z' V' dX' dY' dZ' dV' zX' zY' zZ' zV' t
  change _ = g.form p (Q X Y Z t) (V p) at a
  change _ = g.form p (Q X' Y' Z' t) (V' p) at b
  exact a.trans ((congrArg₂ (fun (L : TangentSpace I₄ p →L[ℝ] TangentSpace I₄ p) v => g.form p (L t) v) Qe eV).trans b.symm)
end TruthMines.BlackHoleUniqueness.NormalCurvature
