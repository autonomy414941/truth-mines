module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.WedgeAlgebra
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The graded Leibniz law for genuine exterior forms

The signed first-slot shuffle is the native alternatized derivative of
a scalar coefficient times a constant covector. Finite-dimensional
covector expansion then gives the local Leibniz rule. It transports
to the actual tangent bundle through each smooth chart.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann

open ContinuousAlternatingMap
open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Cov (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  E [⋀^Fin k]→L[ℝ] ℂ

public theorem covector_cast_eval {k l : ℕ} (h : k = l) (a : E [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin l → E) :
    (cast (congrArg (fun n => E [⋀^Fin n]→L[ℝ] ℂ) h) a) v = a (v ∘ finCongr h) := by
  cases h
  rfl

private theorem wedge_cast_left_eval {k k' l : ℕ} (h : k = k') (a : Cov E k) (b : Cov E l)
    (v : Fin (k' + l) → E) :
    wedgeCovector (cast (congrArg (Cov E) h) a) b v =
      wedgeCovector a b (v ∘ finCongr (congrArg (· + l) h)) := by
  cases h
  rfl

private def wedgeOne {k : ℕ} (a : Cov E 1) (b : Cov E k) : Cov E (k + 1) :=
  cast (congrArg (Cov E) (Nat.add_comm 1 k)) (wedgeCovector a b)

private theorem wedgeOne_assoc {k l : ℕ} (a : Cov E 1) (b : Cov E k) (c : Cov E l)
    (v : Fin (k + l + 1) → E) :
    wedgeOne a (wedgeCovector b c) v =
      wedgeCovector (wedgeOne a b) c (v ∘ finCongr (Nat.add_right_comm k 1 l)) := by
  rw [wedgeOne, covector_cast_eval (Nat.add_comm 1 (k + l)), ← wedgeCovector_assoc_eval,
    wedgeOne, wedge_cast_left_eval (Nat.add_comm 1 k)]
  rfl

private def realOneCovector (L : E →L[ℝ] ℝ) : Cov E 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) (Complex.ofRealCLM.comp L)

private theorem alternatize_smulRight_eq_wedgeOne {k : ℕ} (L : E →L[ℝ] ℝ) (a : Cov E k) :
    alternatizeUncurryFin (L.smulRight a) = wedgeOne (realOneCovector L) a := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [wedgeOne, covector_cast_eval (Nat.add_comm 1 k), wedgeCovector_one_eval,
    alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [show i.removeNth v = v ∘ i.succAbove by rfl]
  simp [realOneCovector, zsmul_eq_mul, Complex.real_smul]

variable [FiniteDimensional ℝ E]

attribute [local instance] finiteCovectors

private def fixedWedgeLeft {k l : ℕ} (a : Cov E k) : Cov E l →L[ℝ] Cov E (k + l) :=
  LinearMap.toContinuousLinearMap (wedgeCovectorBilinear k l a)

private def fixedWedgeRight {k l : ℕ} (b : Cov E l) : Cov E k →L[ℝ] Cov E (k + l) :=
  LinearMap.toContinuousLinearMap ((wedgeCovectorBilinear k l).flip b)

@[simp] private theorem fixedWedgeLeft_apply {k l : ℕ} (a : Cov E k) (b : Cov E l) :
    fixedWedgeLeft a b = wedgeCovector a b := rfl

@[simp] private theorem fixedWedgeRight_apply {k l : ℕ} (a : Cov E k) (b : Cov E l) :
    fixedWedgeRight b a = wedgeCovector a b := rfl

private theorem alternatize_wedge_left {k l : ℕ} (D : E →L[ℝ] Cov E k) (b : Cov E l)
    (v : Fin (k + l + 1) → E) :
    alternatizeUncurryFin (fixedWedgeRight b ∘L D) v =
      wedgeCovector (alternatizeUncurryFin D) b (v ∘ finCongr (Nat.add_right_comm k 1 l)) := by
  let basis := Module.finBasis ℝ (Cov E k)
  let c (i : Fin (Module.finrank ℝ (Cov E k))) : E →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap (basis.coord i)).comp D
  have hD : D = ∑ i, (c i).smulRight (basis i) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [_root_.sum_apply]
    exact (basis.sum_repr (D x)).symm
  change _ = fixedWedgeRight b (alternatizeUncurryFin D) _
  rw [hD, ContinuousLinearMap.comp_finsetSum]
  simp only [← alternatizeUncurryFinCLM_apply, _root_.map_sum,
    ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hcomp : fixedWedgeRight b ∘L (c i).smulRight (basis i) =
      (c i).smulRight (wedgeCovector (basis i) b) := by
    ext x
    simp
  rw [hcomp, alternatizeUncurryFinCLM_apply, alternatizeUncurryFinCLM_apply,
    fixedWedgeRight_apply, alternatize_smulRight_eq_wedgeOne,
    alternatize_smulRight_eq_wedgeOne]
  exact wedgeOne_assoc (realOneCovector (c i)) (basis i) b v

omit [FiniteDimensional ℝ E] in
public theorem wedge_cast_right_eval {k l l' : ℕ} (h : l = l')
    (a : E [⋀^Fin k]→L[ℝ] ℂ) (b : E [⋀^Fin l]→L[ℝ] ℂ) (v : Fin (k + l') → E) :
    wedgeCovector a (cast (congrArg (fun m => E [⋀^Fin m]→L[ℝ] ℂ) h) b) v =
      wedgeCovector a b (v ∘ finCongr (congrArg (k + ·) h)) := by
  cases h
  rfl

omit [FiniteDimensional ℝ E] in
private theorem wedgeOne_assoc_right {k l : ℕ} (a : Cov E k) (t : Cov E 1) (b : Cov E l)
    (v : Fin (k + l + 1) → E) :
    wedgeOne t (wedgeCovector a b) v =
      ((-1 : ℝ) ^ k) • wedgeCovector a (wedgeOne t b) (v ∘ finCongr (Nat.add_assoc k l 1).symm) := by
  have hs : wedgeOne t a = ((-1 : ℝ) ^ k) • wedgeCovector a t := by
    apply ContinuousAlternatingMap.ext
    intro u
    rw [wedgeOne, covector_cast_eval (Nat.add_comm 1 k)]
    simpa only [Nat.mul_one, ContinuousAlternatingMap.smul_apply] using wedgeCovector_swap_eval a t u
  rw [wedgeOne_assoc, hs, wedgeCovector_smul_left]
  simp only [ContinuousAlternatingMap.smul_apply]
  rw [wedgeOne, wedge_cast_right_eval (Nat.add_comm 1 l), ← wedgeCovector_assoc_eval]
  rfl

private theorem alternatize_wedge_right {k l : ℕ} (a : Cov E k) (D : E →L[ℝ] Cov E l)
    (v : Fin (k + l + 1) → E) :
    alternatizeUncurryFin (fixedWedgeLeft a ∘L D) v =
      ((-1 : ℝ) ^ k) • wedgeCovector a (alternatizeUncurryFin D)
        (v ∘ finCongr (Nat.add_assoc k l 1).symm) := by
  let basis := Module.finBasis ℝ (Cov E l)
  let c (i : Fin (Module.finrank ℝ (Cov E l))) : E →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap (basis.coord i)).comp D
  have hD : D = ∑ i, (c i).smulRight (basis i) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [_root_.sum_apply]
    exact (basis.sum_repr (D x)).symm
  change _ = _ • fixedWedgeLeft a (alternatizeUncurryFin D) _
  rw [hD, ContinuousLinearMap.comp_finsetSum]
  simp only [← alternatizeUncurryFinCLM_apply, _root_.map_sum,
    ContinuousAlternatingMap.sum_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hcomp : fixedWedgeLeft a ∘L (c i).smulRight (basis i) =
      (c i).smulRight (wedgeCovector a (basis i)) := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [hcomp, alternatizeUncurryFinCLM_apply, alternatizeUncurryFinCLM_apply,
    fixedWedgeLeft_apply, alternatize_smulRight_eq_wedgeOne, alternatize_smulRight_eq_wedgeOne]
  exact wedgeOne_assoc_right a (realOneCovector (c i)) (basis i) v

private theorem fderiv_wedge {k l : ℕ} {a : E → Cov E k} {b : E → Cov E l} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    fderiv ℝ (fun z => wedgeCovector (a z) (b z)) x =
      fixedWedgeLeft (a x) ∘L fderiv ℝ b x + fixedWedgeRight (b x) ∘L fderiv ℝ a x := by
  let basis := Module.finBasis ℝ (Cov E k)
  let c (i : Fin (Module.finrank ℝ (Cov E k))) : Cov E k →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (basis.coord i)
  let W (i : Fin (Module.finrank ℝ (Cov E k))) : Cov E l →L[ℝ] Cov E (k + l) :=
    fixedWedgeLeft (basis i)
  have expand (u : Cov E k) (w : Cov E l) :
      wedgeCovector u w = ∑ i, (c i u) • W i w := by
    let F := wedgeCovectorBilinear (E := E) k l
    change F u w = ∑ i, (basis.coord i u) • F (basis i) w
    calc
      F u w = F (∑ i, (basis.coord i u) • basis i) w := by
        rw [show (∑ i, (basis.coord i u) • basis i) = u from basis.sum_repr u]
      _ = _ := by
        simp only [_root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have hfun : (fun z => wedgeCovector (a z) (b z)) = fun z => ∑ i, (c i (a z)) • W i (b z) :=
    funext (fun z => expand (a z) (b z))
  have hA (i : Fin (Module.finrank ℝ (Cov E k))) :
      HasFDerivAt (fun z => c i (a z)) (c i ∘L fderiv ℝ a x) x :=
    (c i).hasFDerivAt.comp x ha.hasFDerivAt
  have hB (i : Fin (Module.finrank ℝ (Cov E k))) :
      HasFDerivAt (fun z => W i (b z)) (W i ∘L fderiv ℝ b x) x :=
    (W i).hasFDerivAt.comp x hb.hasFDerivAt
  have hsum : HasFDerivAt (fun z => ∑ i, (c i (a z)) • W i (b z))
      (∑ i, ((c i (a x)) • (W i ∘L fderiv ℝ b x) +
        (c i ∘L fderiv ℝ a x).smulRight (W i (b x)))) x := by
    exact HasFDerivAt.fun_sum (fun i _ => (hA i).fun_smul (hB i))
  rw [hfun, hsum.fderiv]
  apply ContinuousLinearMap.ext
  intro z
  simp only [_root_.sum_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply, Finset.sum_add_distrib,
    ← expand, fixedWedgeLeft_apply, fixedWedgeRight_apply]

/-- The ordinary product rule for Mathlib's native exterior derivative of covector fields. -/
public theorem extDeriv_wedgeCovector_apply {k l : ℕ}
    {a : E → E [⋀^Fin k]→L[ℝ] ℂ} {b : E → E [⋀^Fin l]→L[ℝ] ℂ}
    {x : E} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (v : Fin (k + l + 1) → E) :
    extDeriv (fun z => wedgeCovector (a z) (b z)) x v =
      wedgeCovector (extDeriv a x) (b x) (v ∘ finCongr (Nat.add_right_comm k 1 l)) +
        ((-1 : ℝ) ^ k) •
          wedgeCovector (a x) (extDeriv b x) (v ∘ finCongr (Nat.add_assoc k l 1).symm) := by
  rw [extDeriv, fderiv_wedge ha hb, alternatizeUncurryFin_add, ContinuousAlternatingMap.add_apply,
    alternatize_wedge_right, alternatize_wedge_left, add_comm]
  rfl

end

end TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Filter IsManifold TorusHodgeRiemann
open scoped ContDiff Manifold Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Pulling a chart expression back to the center recovers the original value. -/
public theorem pull_chartForm_center {k : ℕ} (a : FormField E M k) (x : M) :
    (chartForm a x (chartAt E x x)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x : M → E) x) = a x := by
  have hx : x ∈ (chartAt E x).source := mem_chart_source E x
  have hchart (v : E) :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E x).symm : E → M) (chartAt E x x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x : M → E) x v) : E) = v := by
    have h := (mdifferentiable_chart (I := 𝓘(ℝ, E)) x).symm_comp_deriv hx
    exact DFunLike.congr_fun h v
  apply ContinuousAlternatingMap.ext
  intro v
  change a ((chartAt E x).symm (chartAt E x x))
    (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E x).symm : E → M) (chartAt E x x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x : M → E) x (v i))) = a x v
  rw [show (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E x).symm : E → M) (chartAt E x x)
     (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x : M → E) x (v i))) = v from
       funext (fun i => hchart (v i)), (chartAt E x).left_inv hx]

variable [FiniteDimensional ℝ E]

/-- The usual graded Leibniz law on smooth forms on the actual manifold. -/
public theorem SmoothForm.exteriorDerivative_wedge {k l : ℕ}
    (a : SmoothForm E M k) (b : SmoothForm E M l) :
    (a.wedge b).exteriorDerivative =
      cast (congrArg (SmoothForm E M) (Nat.add_right_comm k 1 l))
        (a.exteriorDerivative.wedge b) +
      ((-1 : ℝ) ^ k) • cast (congrArg (SmoothForm E M) (Nat.add_assoc k l 1).symm)
        (a.wedge b.exteriorDerivative) := by
  apply SmoothForm.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  let y : E := chartAt E x x
  let L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x : M → E) x
  have ha : DifferentiableAt ℝ (chartForm a.field x) y :=
    (a.contDiffAt_chartForm x ((chartAt E x).map_source (mem_chart_source E x))).differentiableAt
      (by simp)
  have hb : DifferentiableAt ℝ (chartForm b.field x) y :=
    (b.contDiffAt_chartForm x ((chartAt E x).map_source (mem_chart_source E x))).differentiableAt
      (by simp)
  have hW : chartForm (wedgeField a.field b.field) x =
      fun z => wedgeCovector (chartForm a.field x z) (chartForm b.field x z) :=
    funext (chartForm_wedgeField a.field b.field x)
  have hA (u : Fin ((k + 1) + l) → TangentSpace 𝓘(ℝ, E) x) :
      wedgeCovector (a.exteriorDerivative.field x) (b.field x) u =
        wedgeCovector (extDeriv (chartForm a.field x) y) (chartForm b.field x y) (L ∘ u) := by
    change wedgeCovector ((extDeriv (chartForm a.field x) y).compContinuousLinearMap L)
      (b.field x) u = _
    calc
      _ = wedgeCovector ((extDeriv (chartForm a.field x) y).compContinuousLinearMap L)
          ((chartForm b.field x y).compContinuousLinearMap L) u := by
        rw [show (chartForm b.field x y).compContinuousLinearMap L = b.field x from
          pull_chartForm_center b.field x]
      _ = _ := (DFunLike.congr_fun (wedgeCovector_compContinuousLinearMap _ _ L) u).symm
  have hB (u : Fin (k + (l + 1)) → TangentSpace 𝓘(ℝ, E) x) :
      wedgeCovector (a.field x) (b.exteriorDerivative.field x) u =
        wedgeCovector (chartForm a.field x y) (extDeriv (chartForm b.field x) y) (L ∘ u) := by
    change wedgeCovector (a.field x)
      ((extDeriv (chartForm b.field x) y).compContinuousLinearMap L) u = _
    calc
      _ = wedgeCovector ((chartForm a.field x y).compContinuousLinearMap L)
          ((extDeriv (chartForm b.field x) y).compContinuousLinearMap L) u := by
        rw [show (chartForm a.field x y).compContinuousLinearMap L = a.field x from
          pull_chartForm_center a.field x]
      _ = _ := (DFunLike.congr_fun (wedgeCovector_compContinuousLinearMap _ _ L) u).symm
  change extDeriv (chartForm (wedgeField a.field b.field) x) y (L ∘ v) =
    (cast (congrArg (SmoothForm E M) (Nat.add_right_comm k 1 l)) (a.exteriorDerivative.wedge b)).field x v +
      ((-1 : ℝ) ^ k) •
        (cast (congrArg (SmoothForm E M) (Nat.add_assoc k l 1).symm) (a.wedge b.exteriorDerivative)).field x v
  rw [hW, extDeriv_wedgeCovector_apply ha hb, SmoothForm.cast_field_apply, SmoothForm.cast_field_apply,
    SmoothForm.wedge_field, SmoothForm.wedge_field, hA, hB]
  rfl

end

end TruthMines.Core.AlgebraicGeometry.Hodge
