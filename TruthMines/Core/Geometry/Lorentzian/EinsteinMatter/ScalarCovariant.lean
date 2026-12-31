module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.FormConnection
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Real scalar fields and their actual covariant Hessian

The differential is the native one-form obtained by exterior differentiation
of the scalar function as a zero-form. Its tensorial covariant derivative is
symmetric for a torsion-free connection, and its traces are genuine metric
traces in all dimensions.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter FiberBundle IsManifold
open scoped Manifold ContDiff Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian

open TruthMines.Core.AlgebraicGeometry.Hodge

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- An actual smooth real-valued function as a native differential zero-form. -/
def scalarZeroForm (φ : M → ℝ) (hφ : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ φ) :
    CoefficientSmoothForm E M ℝ 0 := by
  let A : CoefficientFormField E M ℝ 0 := fun q =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I₀ q) (Fin 0) (φ q)
  refine ⟨A, ?_⟩
  intro x
  let c := chartAt E x
  have h : ContDiffOn ℝ ∞ (φ ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.mp
      (hφ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x)))
  let e := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearEquiv
  have heq : chartForm A x = e ∘ φ ∘ c.symm := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [heq]
  exact e.contDiff.comp_contDiffOn h

/-- The exterior derivative of the smooth scalar is its actual manifold
differential as a one-form. -/
theorem scalarZeroForm_differential (φ : M → ℝ) (hφ : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ φ)
    (p : M) : formOne (scalarZeroForm φ hφ).exteriorDerivative p = mvfderiv I₀ φ p := by
  ext t
  rw [formOne_apply]
  let c := chartAt E p
  let J : TangentSpace I₀ p →L[ℝ] E := mvfderiv I₀ c p
  have hp : p ∈ c.source := mem_chart_source E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := chart_mem_maximalAtlas p
  have h : chartForm (scalarZeroForm φ hφ).field p =
      fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (φ (c.symm x)) := by
    funext x; apply ContinuousAlternatingMap.ext; intro v; rfl
  change extDeriv (chartForm (scalarZeroForm φ hφ).field p) (c p) (fun i => J (![t] i)) =
    mvfderiv I₀ φ p t
  rw [h,extDeriv_constOfIsEmpty]
  change fderiv ℝ (fun x => φ (c.symm x)) (c p) (J t) = _
  have ht : AtlasChart.field c (J t) p = t :=
    (AtlasChart.deriv_invertible c hc hp).injective (AtlasChart.push_field c hc (J t) hp)
  calc
    _ = mfderiv I₀ 𝓘(ℝ,ℝ) φ p (AtlasChart.field c (J t) p) :=
      (AtlasChart.rate c hc hp φ (J t)).symm
    _ = _ := by rw [ht]; rfl

theorem oneForm_pair_mdifferentiable (D : Conn)
    (A : CoefficientSmoothForm E M ℝ 1) (p : M) (Y : Fld)
    (hY : MDiffAt (T% Y) p) :
    MDiffAt (fun q => formOne A q (Y q)) p := by
  let V : Fin 1 → Fld := fun _ => Y
  have h := (covariantFormRate_eqAt D A p (0 : TangentSpace I₀ p) V (fun _ => hY)).1
  have e : (fun q => A.field q (fun i => V i q)) = fun q => formOne A q (Y q) := by
    funext q
    rw [formOne_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  rwa [e] at h

/-- The connection derivative of a one-form, tested on a tangent field, with
the remaining slot the actual derivative direction. -/
def oneFormRate (D : Conn) (A : CoefficientSmoothForm E M ℝ 1) (p : M) (Y : Fld) :
    TangentSpace I₀ p →L[ℝ] ℝ :=
  mvfderiv I₀ (fun q => formOne A q (Y q)) p - (formOne A p).comp (D Y p)

theorem oneFormRate_tensorial (D : Conn)
    (A : CoefficientSmoothForm E M ℝ 1) (p : M) :
    TensorialAt I₀ E (oneFormRate D A p) p := by
  constructor
  · intro f Y hf hY
    have e : (fun q => formOne A q ((f • Y) q)) = f • (fun q => formOne A q (Y q)) := by
      funext q
      exact map_smul (formOne A q) (f q) (Y q)
    ext1 t
    unfold oneFormRate
    rw [e,mvfderiv_smul hf (oneForm_pair_mdifferentiable D A p Y hY),
      D.isCovariantDerivativeOnUniv.leibniz hY hf]
    simp only [ContinuousLinearMap.comp_apply,sub_apply,add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
    ring
  · intro Y Z hY hZ
    have e : (fun q => formOne A q ((Y+Z) q)) =
        (fun q => formOne A q (Y q)) + (fun q => formOne A q (Z q)) := by
      funext q
      exact map_add (formOne A q) (Y q) (Z q)
    ext1 t
    unfold oneFormRate
    rw [e,mvfderiv_add (oneForm_pair_mdifferentiable D A p Y hY)
      (oneForm_pair_mdifferentiable D A p Z hZ), D.isCovariantDerivativeOnUniv.add hY hZ]
    simp only [ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_add,Pi.add_apply]
    abel

/-- The intrinsic bilinear covariant derivative of a real one-form. The first
argument is the actual derivative direction. -/
def covariantOneForm (D : Conn) (A : CoefficientSmoothForm E M ℝ 1) (p : M) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  (TensorialAt.mkHom (oneFormRate D A p) p (oneFormRate_tensorial D A p)).flip

theorem covariantOneForm_apply (D : Conn) (A : CoefficientSmoothForm E M ℝ 1) (p : M)
    (Y : Fld) (hY : MDiffAt (T% Y) p) (t : TangentSpace I₀ p) :
    covariantOneForm D A p t (Y p) =
      mvfderiv I₀ (fun q => formOne A q (Y q)) p t - formOne A p (D Y p t) := by
  unfold covariantOneForm
  rw [ContinuousLinearMap.flip_apply,TensorialAt.mkHom_apply _ hY]
  rfl

theorem covariantOneForm_eq_rate (D : Conn) (A : CoefficientSmoothForm E M ℝ 1) (p : M)
    (t v : TangentSpace I₀ p) :
    covariantOneForm D A p t v = covariantFormRate D A p t ![v] := by
  let Y := extend E v
  let V : Fin 1 → Fld := fun _ => Y
  have hY : MDiffAt (T% Y) p := mdifferentiableAt_extend I₀ E v
  have he : (fun i => V i p) = ![v] := by
    funext i; fin_cases i; simp [V,Y]
  have h := (covariantFormRate_eqAt D A p t V (fun _ => hY)).2
  rw [he,Fin.sum_univ_one] at h
  have e : (fun q => A.field q (fun i => V i q)) = fun q => formOne A q (Y q) := by
    funext q; rw [formOne_apply]; congr 1; funext i; fin_cases i; rfl
  have ec : Function.update (![v] : Fin 1 → TangentSpace I₀ p) 0 (D (V 0) p t) =
      ![D Y p t] := by funext i; fin_cases i; simp [V]
  rw [e,ec,← formOne_apply] at h
  have r := covariantOneForm_apply D A p Y hY t
  simpa only [Y,extend_apply_self] using r.trans h.symm

/-- The differential of the one-form is exactly its skew covariant
derivative. This specializes to symmetry of every real scalar Hessian. -/
theorem exteriorDerivative_one_eq_covariant (D : Conn) (ht : D.torsion = 0)
    (A : CoefficientSmoothForm E M ℝ 1) (p : M) (u v : TangentSpace I₀ p) :
    A.exteriorDerivative.field p ![u,v] =
      covariantOneForm D A p u v - covariantOneForm D A p v u := by
  rw [covariantOneForm_eq_rate,covariantOneForm_eq_rate,exteriorDerivative_one_eq D ht]

theorem scalarHessian_symmetric (D : Conn) (ht : D.torsion = 0)
    (φ : M → ℝ) (hφ : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ φ) (p : M)
    (u v : TangentSpace I₀ p) :
    covariantOneForm D (scalarZeroForm φ hφ).exteriorDerivative p u v =
      covariantOneForm D (scalarZeroForm φ hφ).exteriorDerivative p v u := by
  have h := exteriorDerivative_one_eq_covariant D ht (scalarZeroForm φ hφ).exteriorDerivative p u v
  rw [(scalarZeroForm φ hφ).exteriorDerivative_exteriorDerivative] at h
  change 0 = _ at h
  exact sub_eq_zero.mp h.symm

end TruthMines.Core.Geometry.Lorentzian
