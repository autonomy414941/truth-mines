module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.CovariantSecondForm
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.ContractedBianchi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The induced derivative and divergence of covariant two-tensors

The derivative of a genuine bilinear tensor is tensorial, provided its
evaluations on actual differentiable tangent fields are differentiable.
This local regularity condition is deduced for the matter fields below.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set FiberBundle
open scoped Manifold ContDiff Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- Local first-order regularity of an actual bilinear field. -/
def BilinearDifferentiableAt (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ) (p : M) : Prop :=
  ∀ Y Z : Fld, MDiffAt (T% Y) p → MDiffAt (T% Z) p →
    MDiffAt (fun q => K q (Y q) (Z q)) p

/-- The uncontracted induced connection, tested on fields and taking values in
the direction covector. -/
def bilinearRate (D : Conn) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ) (p : M) (Y Z : Fld) :
    TangentSpace I₀ p →L[ℝ] ℝ :=
  mvfderiv I₀ (fun q => K q (Y q) (Z q)) p -
    ((K p).flip (Z p)).comp (D Y p) - (K p (Y p)).comp (D Z p)

theorem bilinearRate_tensorial_left (D : Conn) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (p : M) (h : BilinearDifferentiableAt K p) (Z : Fld) (hZ : MDiffAt (T% Z) p) :
    TensorialAt I₀ E (fun Y => bilinearRate D K p Y Z) p := by
  constructor
  · intro f Y hf hY
    have eq : (fun q => K q ((f • Y) q) (Z q)) = f • (fun q => K q (Y q) (Z q)) := by
      funext q
      change K q (f q • Y q) (Z q) = f q * K q (Y q) (Z q)
      rw [map_smul]; rfl
    ext1 t
    unfold bilinearRate
    rw [eq,mvfderiv_smul hf (h Y Z hY hZ),D.isCovariantDerivativeOnUniv.leibniz hY hf]
    simp only [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
      Pi.smul_apply,map_smul,map_add,smul_eq_mul]
    have e : (f • Y) p = f p • Y p := rfl
    rw [e,map_smul]
    simp only [smul_apply,smul_eq_mul]
    ring
  · intro Y Y' hY hY'
    have eq : (fun q => K q ((Y + Y') q) (Z q)) =
        (fun q => K q (Y q) (Z q)) + (fun q => K q (Y' q) (Z q)) := by
      funext q
      change K q (Y q + Y' q) (Z q) = K q (Y q) (Z q) + K q (Y' q) (Z q)
      rw [map_add]; rfl
    ext1 t
    unfold bilinearRate
    rw [eq,mvfderiv_add (h Y Z hY hZ) (h Y' Z hY' hZ),D.isCovariantDerivativeOnUniv.add hY hY']
    simp only [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      add_apply,Pi.add_apply,map_add]
    abel

private theorem bilinearRate_flip (D : Conn) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ) (p : M) (Y Z : Fld) :
    bilinearRate D (fun q => (K q).flip) p Z Y = bilinearRate D K p Y Z := by
  ext1 t
  simp only [bilinearRate,ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply,sub_apply]
  abel

theorem bilinearRate_tensorial_right (D : Conn) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (p : M) (h : BilinearDifferentiableAt K p) (Y : Fld) (hY : MDiffAt (T% Y) p) :
    TensorialAt I₀ E (fun Z => bilinearRate D K p Y Z) p := by
  have h' : BilinearDifferentiableAt (fun q => (K q).flip) p :=
    fun A B hA hB => h B A hB hA
  have hT := bilinearRate_tensorial_left D (fun q => (K q).flip) p h' Y hY
  have eq : (fun Z => bilinearRate D (fun q => (K q).flip) p Z Y) =
      fun Z => bilinearRate D K p Y Z := funext fun Z => bilinearRate_flip D K p Y Z
  rwa [eq] at hT

/-- The actual tensorial covariant derivative, with the direction in the final
slot. It is constructed from the operation on genuine differentiable germs. -/
def bilinearCovariantDerivative (D : Conn) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (p : M) (h : BilinearDifferentiableAt K p) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  TensorialAt.mkHom₂ (bilinearRate D K p) p
    (bilinearRate_tensorial_left D K p h) (bilinearRate_tensorial_right D K p h)

theorem bilinearCovariantDerivative_apply (D : Conn) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (p : M) (h : BilinearDifferentiableAt K p) (Y Z : Fld) (hY : MDiffAt (T% Y) p)
    (hZ : MDiffAt (T% Z) p) (t : TangentSpace I₀ p) :
    bilinearCovariantDerivative D K p h (Y p) (Z p) t =
    mvfderiv I₀ (fun q => K q (Y q) (Z q)) p t -
      K p (D Y p t) (Z p) - K p (Y p) (D Z p t) := by
  unfold bilinearCovariantDerivative
  rw [TensorialAt.mkHom₂_apply _ _ hY hZ]
  rfl

/-- Agreement with the previously defined native covariant second-form
derivative, rather than a second choice of the derivative. -/
theorem bilinearCovariantDerivative_eqAt (D : Conn) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (p : M) (h : BilinearDifferentiableAt K p) (t u v : TangentSpace I₀ p) :
    bilinearCovariantDerivative D K p h u v t = covariantSecondFormAt D K p t u v := by
  have e := bilinearCovariantDerivative_apply D K p h (extend E u) (extend E v)
    (mdifferentiableAt_extend I₀ E u) (mdifferentiableAt_extend I₀ E v) t
  simpa only [extend_apply_self, covariantSecondFormAt, covariantSecondFormAlong] using e

/-- The true one-form divergence, using the metric contraction of the
tensorial covariant derivative. -/
def bilinearDivergence (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ) (p : M) (h : BilinearDifferentiableAt K p) :
    TangentSpace I₀ p →L[ℝ] ℝ :=
  ({ toFun := fun w => g.metricTrace p ((bilinearCovariantDerivative D K p h).flip w)
     map_add' := by intro u v; rw [map_add,map_add]
     map_smul' := by intro a u; rw [map_smul,map_smul]; rfl } :
       TangentSpace I₀ p →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- In any genuine basis the intrinsic divergence is exactly the inverse
Gram matrix contraction of the native point derivative. -/
theorem bilinearDivergence_in_basis (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ) (p : M) (h : BilinearDifferentiableAt K p)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I₀ p))
    (w : TangentSpace I₀ p) :
    bilinearDivergence g D K p h w =
      ∑ i, ∑ j, (ChartMetricGram.gram g p b)⁻¹ i j * covariantSecondFormAt D K p (b j) (b i) w := by
  change g.metricTrace p ((bilinearCovariantDerivative D K p h).flip w) = _
  rw [g.metricTrace_eq_inverseGram_sum p b]
  simp only [ContinuousLinearMap.flip_apply, bilinearCovariantDerivative_eqAt]


/-- Contracting the actual metric commutes with covariant differentiation.
The varying Gram matrix has zero first jet in a genuinely normal extension
of an arbitrary tangent basis. -/
theorem metricTrace_rate_in_basis (g : PseudoRiemannianMetric I₀ M)
    (D : Conn) (hc : g.Compatible D) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ) (p : M)
    (hK : BilinearDifferentiableAt K p) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I₀ p)) (t : TangentSpace I₀ p) :
    MDiffAt (fun q => g.metricTrace q (K q)) p ∧
    mvfderiv I₀ (fun q => g.metricTrace q (K q)) p t =
      ∑ i, ∑ j, (ChartMetricGram.gram g p b)⁻¹ i j *
        covariantSecondFormAt D K p t (b i) (b j) := by
  classical
  let c := chartAt E p
  have hp : p ∈ c.source := mem_chart_source E p
  have hchart : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  choose F hb hz hs using (fun i : ι => NormalFrame.exists_normal_extension D c hchart hp (b i))
  have hF (i : ι) : MDiffAt (T% (F i)) p :=
    ((hs i p hp).contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  refine CurvatureOperator.metricTrace_rate_normalFrame g D hc K b F hb hF hz t
    (fun i j => hK (F i) (F j) (hF i) (hF j)) ?_
  intro i j
  have h := bilinearCovariantDerivative_apply D K p hK (F i) (F j) (hF i) (hF j) t
  rw [bilinearCovariantDerivative_eqAt,hb,hb,hz,hz] at h
  simpa only [zero_apply,map_zero,sub_zero] using h.symm


/-- Insert the genuine directional tangent vector into the tensorial
covariant derivative, leaving the two tensor slots. -/
def bilinearRateInDirection (D : Conn) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ) (p : M)
    (h : BilinearDifferentiableAt K p) (t : TangentSpace I₀ p) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v => bilinearCovariantDerivative D K p h u v t)
    (fun u u' v => by simp)
    (fun r u v => by simp)
    (fun u v v' => by simp)
    (fun r u v => by simp)).toContinuousBilinearMap

@[simp] theorem bilinearRateInDirection_apply (D : Conn) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ) (p : M)
    (h : BilinearDifferentiableAt K p) (t u v : TangentSpace I₀ p) :
    bilinearRateInDirection D K p h t u v = covariantSecondFormAt D K p t u v :=
  bilinearCovariantDerivative_eqAt D K p h t u v

/-- Coordinate-free trace differentiation of a real covariant two-tensor. -/
theorem metricTrace_rate (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hc : g.Compatible D) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ) (p : M)
    (hK : BilinearDifferentiableAt K p) (t : TangentSpace I₀ p) :
    MDiffAt (fun q => g.metricTrace q (K q)) p ∧
    mvfderiv I₀ (fun q => g.metricTrace q (K q)) p t =
      g.metricTrace p (bilinearRateInDirection D K p hK t) := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I₀ p)
  have h := metricTrace_rate_in_basis g D hc K p hK b t
  refine ⟨h.1, ?_⟩
  rw [h.2,g.metricTrace_eq_inverseGram_sum p b]
  simp only [bilinearRateInDirection_apply]

end TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking

