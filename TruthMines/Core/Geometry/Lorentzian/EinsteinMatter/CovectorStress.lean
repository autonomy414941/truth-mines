module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.ScalarCovariant
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.TensorRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Intrinsic covector stress and the scalar energy identity

The quadratic stress is an actual tensor formed with the inverse metric.
Its divergence is computed by genuine covariant differentiation, including
the first jet of the varying metric. The scalar field equation yields
conservation; the same covector identity supplies the Proca mass term.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter FiberBundle IsManifold
open scoped ContDiff Manifold Topology BigOperators Matrix

namespace TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.AlgebraicGeometry.Hodge SpacelikeMarking

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
namespace PseudoRiemannianMetric

/-- The inverse metric applied to two genuine covectors. -/
def covectorPair (g : PseudoRiemannianMetric I₀ M) (p : M) (α β : TangentSpace I₀ p →L[ℝ] ℝ) : ℝ := β ((g.musical p).symm α.toLinearMap)

/-- The inverse-metric pairing is precisely the intrinsic metric contraction
of the ordinary covector tensor product. -/
theorem covectorPair_eq_metricTrace (g : PseudoRiemannianMetric I₀ M) (p : M) (α β : TangentSpace I₀ p →L[ℝ] ℝ) :
    g.covectorPair p α β = g.metricTrace p (α.smulRight β) := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I₀ p)
  have ha : α.toLinearMap = ∑ i, α (b i) • b.coord i := by
    apply b.ext
    intro j
    simp [LinearMap.sum_apply,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,mul_ite]
  rw [g.metricTrace_in_basis p b]
  unfold covectorPair
  rw [ha,map_sum,map_sum]
  simp only [map_smul,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem covectorPair_symm (g : PseudoRiemannianMetric I₀ M) (p : M) (α β : TangentSpace I₀ p →L[ℝ] ℝ) :
    g.covectorPair p α β = g.covectorPair p β α := by
  let u := (g.musical p).symm α.toLinearMap
  let v := (g.musical p).symm β.toLinearMap
  have hu : ∀ w : TangentSpace I₀ p, g.form p u w = α w := by
    intro w
    exact DFunLike.congr_fun ((g.musical p).apply_symm_apply α.toLinearMap) w
  have hv : ∀ w : TangentSpace I₀ p, g.form p v w = β w := by
    intro w
    exact DFunLike.congr_fun ((g.musical p).apply_symm_apply β.toLinearMap) w
  change β u = α v
  rw [← hu,← hv,g.symmetric p]

@[simp] theorem covectorPair_metric_left (g : PseudoRiemannianMetric I₀ M) (p : M) (v : TangentSpace I₀ p) (α : TangentSpace I₀ p →L[ℝ] ℝ) :
    g.covectorPair p (g.form p v) α = α v := by
  change α ((g.musical p).symm (g.musical p v)) = _
  rw [LinearEquiv.symm_apply_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem covectorPair_in_basis (g : PseudoRiemannianMetric I₀ M) (p : M) (b : Module.Basis ι ℝ (TangentSpace I₀ p)) (α β : TangentSpace I₀ p →L[ℝ] ℝ) :
    g.covectorPair p α β =
      ∑ i, ∑ j, (ChartMetricGram.gram g p b)⁻¹ i j * α (b i) * β (b j) := by
  rw [g.covectorPair_eq_metricTrace p,g.metricTrace_eq_inverseGram_sum p b]
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_assoc]

end PseudoRiemannianMetric

variable (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D)

/-- Squared inverse-metric norm of an actual covector field (not necessarily
nonnegative in the Lorentzian signature). -/
def oneFormNormSq (g : PseudoRiemannianMetric I₀ M) (A : CoefficientSmoothForm E M ℝ 1) (p : M) : ℝ :=
  g.covectorPair p (formOne A p) (formOne A p)

/-- Metric compatibility gives the usual first derivative of the squared
covector norm in arbitrary signature. The nearby frame is genuine, and the
inverse Gram matrix has zero first jet at the point. -/
theorem oneFormNormSq_rate (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (A : CoefficientSmoothForm E M ℝ 1) (p : M) (t : TangentSpace I₀ p) :
    MDiffAt (oneFormNormSq g A) p ∧
      mvfderiv I₀ (oneFormNormSq g A) p t =
        2 * g.covectorPair p (covariantOneForm D A p t) (formOne A p) := by
  let K (q : M) := (formOne A q).smulRight (formOne A q)
  have hK : BilinearDifferentiableAt K p := by
    intro Y Z hY hZ
    change MDiffAt ((fun q => formOne A q (Y q)) * (fun q => formOne A q (Z q))) p
    exact (oneForm_pair_mdifferentiable D A p Y hY).mul (oneForm_pair_mdifferentiable D A p Z hZ)
  have e : oneFormNormSq g A = fun q => g.metricTrace q (K q) := by
    funext q
    exact g.covectorPair_eq_metricTrace q _ _
  have h := metricTrace_rate g D hc K p hK t
  refine ⟨by rw [e]; exact h.1, ?_⟩
  rw [e,h.2]
  let α := formOne A p
  let H := covariantOneForm D A p t
  have eq : bilinearRateInDirection D K p hK t = H.smulRight α + α.smulRight H := by
    ext u v
    let Y := extend E u
    let Z := extend E v
    have hY : MDiffAt (T% Y) p := mdifferentiableAt_extend I₀ E u
    have hZ : MDiffAt (T% Z) p := mdifferentiableAt_extend I₀ E v
    have r := bilinearCovariantDerivative_apply D K p hK Y Z hY hZ t
    rw [bilinearCovariantDerivative_eqAt] at r
    simp only [Y,Z,extend_apply_self] at r
    change covariantSecondFormAt D K p t u v =
      mvfderiv I₀ ((fun q => formOne A q (Y q)) * (fun q => formOne A q (Z q))) p t -
      K p (D Y p t) v - K p u (D Z p t) at r
    rw [mvfderiv_mul (oneForm_pair_mdifferentiable D A p Y hY)
      (oneForm_pair_mdifferentiable D A p Z hZ)] at r
    have dY := covariantOneForm_apply D A p Y hY t
    have dZ := covariantOneForm_apply D A p Z hZ t
    simp only [Y,Z,extend_apply_self] at dY dZ
    rw [bilinearRateInDirection_apply,r]
    simp only [K,ContinuousLinearMap.smulRight_apply,smul_apply,add_apply,smul_eq_mul,Y,Z,extend_apply_self] at *
    dsimp [H,α]
    rw [dY,dZ]
    ring
  rw [eq,map_add,←g.covectorPair_eq_metricTrace,←g.covectorPair_eq_metricTrace,
    g.covectorPair_symm p α H]
  dsimp [H,α]
  ring


/-- The standard rank-one minus metric trace stress with an arbitrary
scalar potential. Scalar stress and the Proca mass term are instances. -/
def covectorStress (g : PseudoRiemannianMetric I₀ M) (A : CoefficientSmoothForm E M ℝ 1) (U : M → ℝ) (p : M) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  (formOne A p).smulRight (formOne A p) - (oneFormNormSq g A p / 2 + U p) • g.form p

theorem covectorStress_differentiable (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (A : CoefficientSmoothForm E M ℝ 1)
    (U : M → ℝ) (p : M) (hU : MDiffAt U p) :
    BilinearDifferentiableAt (covectorStress g A U) p := by
  intro Y Z hY hZ
  have hN := (oneFormNormSq_rate g D hc A p (0 : TangentSpace I₀ p)).1
  have hPot : MDiffAt (fun q => oneFormNormSq g A q / 2 + U q) p :=
    (hN.div mdifferentiableAt_const (by norm_num)).add hU
  have hpair := g.pairField_mdifferentiableAt Y Z p hY hZ
  have hY' := oneForm_pair_mdifferentiable D A p Y hY
  have hZ' := oneForm_pair_mdifferentiable D A p Z hZ
  have eq : (fun q => covectorStress g A U q (Y q) (Z q)) =
      (fun q => formOne A q (Y q)) * (fun q => formOne A q (Z q)) -
        (fun q => oneFormNormSq g A q / 2 + U q) * g.pairField Y Z := by
    funext q
    rfl
  rw [eq]
  exact (hY'.mul hZ').sub (hPot.mul hpair)

/-- Tensorial first derivative of the covector stress. -/
theorem covectorStress_rate (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (A : CoefficientSmoothForm E M ℝ 1)
    (U : M → ℝ) (p : M) (hU : MDiffAt U p) (t v w : TangentSpace I₀ p) :
    covariantSecondFormAt D (covectorStress g A U) p t v w =
      covariantOneForm D A p t v * formOne A p w +
      formOne A p v * covariantOneForm D A p t w -
      (g.covectorPair p (covariantOneForm D A p t) (formOne A p) +
        mvfderiv I₀ U p t) * g.form p v w := by
  let c := chartAt E p
  have hp : p ∈ c.source := mem_chart_source E p
  have hchart : c ∈ IsManifold.maximalAtlas I₀ ∞ M := chart_mem_maximalAtlas p
  obtain ⟨Y,hv,hY0,hYs⟩ := NormalFrame.exists_normal_extension D c hchart hp v
  obtain ⟨Z,hw,hZ0,hZs⟩ := NormalFrame.exists_normal_extension D c hchart hp w
  have hY : MDiffAt (T% Y) p :=
    ((hYs p hp).contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hZ : MDiffAt (T% Z) p :=
    ((hZs p hp).contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have h := covectorStress_differentiable g D hc A U p hU
  have hrate := bilinearCovariantDerivative_apply D (covectorStress g A U) p h Y Z hY hZ t
  rw [bilinearCovariantDerivative_eqAt,hv,hw,hY0,hZ0] at hrate
  simp only [ContinuousLinearMap.zero_apply,map_zero,zero_apply,sub_zero] at hrate
  have e : (fun q => covectorStress g A U q (Y q) (Z q)) =
      (fun q => formOne A q (Y q)) * (fun q => formOne A q (Z q)) -
        (fun q => oneFormNormSq g A q / 2 + U q) * g.pairField Y Z := funext fun q => rfl
  rw [hrate,e]
  have hn := oneFormNormSq_rate g D hc A p t
  have dY := oneForm_pair_mdifferentiable D A p Y hY
  have dZ := oneForm_pair_mdifferentiable D A p Z hZ
  have dG := NormalFrame.pairField_zero_firstJet g D hc Y Z hY hZ hY0 hZ0
  have dG' : mvfderiv I₀ (g.pairField Y Z) p = 0 := by
    unfold mvfderiv
    rw [dG.mfderiv]
    simp
  have drY := covariantOneForm_apply D A p Y hY t
  have drZ := covariantOneForm_apply D A p Z hZ t
  rw [hv,hY0] at drY
  rw [hw,hZ0] at drZ
  simp only [ContinuousLinearMap.zero_apply,map_zero,sub_zero] at drY drZ
  have ep : (fun q => oneFormNormSq g A q / 2 + U q) =
      (fun _ : M => (1/2 : ℝ)) * oneFormNormSq g A + U := by
    funext q; change oneFormNormSq g A q/2 + U q = (1/2)*oneFormNormSq g A q+U q; ring
  have dp' : MDiffAt ((fun _ : M => (1/2 : ℝ)) * oneFormNormSq g A + U) p :=
    (mdifferentiableAt_const.mul hn.1).add hU
  rw [ep,mvfderiv_sub (dY.mul dZ) (dp'.mul dG.mdifferentiableAt),
    mvfderiv_mul dY dZ,mvfderiv_mul dp' dG.mdifferentiableAt,
    mvfderiv_add (mdifferentiableAt_const.mul hn.1) hU,
    mvfderiv_mul (show MDiffAt (fun _ : M => (1/2 : ℝ)) p from mdifferentiableAt_const) hn.1,dG',mvfderiv_const]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,zero_apply,mul_zero,add_zero,
    zero_add,←drY,←drZ,hn.2, hv,hw,PseudoRiemannianMetric.pairField]
  ring


namespace PseudoRiemannianMetric

/-- The inverse metric is symmetric, so the trace of a bilinear tensor
does not change when its covariant arguments are interchanged. -/
theorem metricTrace_flip (g : PseudoRiemannianMetric I₀ M) (p : M) (B : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ) :
    g.metricTrace p B.flip = g.metricTrace p B := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I₀ p)
  rw [g.metricTrace_eq_inverseGram_sum p b,g.metricTrace_eq_inverseGram_sum p b,Finset.sum_comm]
  have hs : (ChartMetricGram.gram g p b).IsSymm := by
    ext i j
    exact g.symmetric p _ _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs.inv.apply i j]
  rfl

end PseudoRiemannianMetric

/-- The actual covector stress has a source identity even without closure
or field equations. The antisymmetric derivative term is the one that
cancels the Maxwell source in the massive Proca system. -/
theorem covectorStress_divergence (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (A : CoefficientSmoothForm E M ℝ 1)
    (U : M → ℝ) (p : M) (hU : MDiffAt U p) (w : TangentSpace I₀ p) :
    bilinearDivergence g D (covectorStress g A U) p
        (covectorStress_differentiable g D hc A U p hU) w =
      g.metricTrace p (covariantOneForm D A p) * formOne A p w +
      g.covectorPair p ((covariantOneForm D A p).flip w) (formOne A p) -
      g.covectorPair p (covariantOneForm D A p w) (formOne A p) -
      mvfderiv I₀ U p w := by
  let H := covariantOneForm D A p
  let α := formOne A p
  let J := (1/2 : ℝ) • mvfderiv I₀ (oneFormNormSq g A) p + mvfderiv I₀ U p
  let L := α w • H.flip + α.smulRight (H.flip w) - (g.form p w).smulRight J
  have hj (t : TangentSpace I₀ p) : J t = g.covectorPair p (H t) α + mvfderiv I₀ U p t := by
    have h := (oneFormNormSq_rate g D hc A p t).2
    simp only [J,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,h,H,α]
    ring
  have he : (bilinearCovariantDerivative D (covectorStress g A U) p
      (covectorStress_differentiable g D hc A U p hU)).flip w = L := by
    ext u t
    rw [ContinuousLinearMap.flip_apply,bilinearCovariantDerivative_eqAt,
      covectorStress_rate g D hc A U p hU t u w]
    simp only [L,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul,hj]
    rw [g.symmetric p w u]
    dsimp [H,α]
    ring
  change g.metricTrace p ((bilinearCovariantDerivative D (covectorStress g A U) p _).flip w) = _
  rw [he]
  dsimp [L]
  have hs := (g.metricTrace p).map_sub (α w • H.flip + α.smulRight (H.flip w)) ((g.form p w).smulRight J)
  have ha := (g.metricTrace p).map_add (α w • H.flip) (α.smulRight (H.flip w))
  have hm := (g.metricTrace p).map_smul (α w) H.flip
  rw [hs,ha,hm,g.metricTrace_flip p H,
    ←g.covectorPair_eq_metricTrace p α (H.flip w),
    ←g.covectorPair_eq_metricTrace p (g.form p w) J,
    g.covectorPair_symm p α (H.flip w),g.covectorPair_metric_left p w J,hj]
  simp only [smul_eq_mul]
  dsimp [H,α]
  ring

/-- The standard real scalar stress for a smooth function and smooth
potential, with kinetic norm and potential measured in the actual metric. -/
def scalarStress (g : PseudoRiemannianMetric I₀ M) (φ : M → ℝ) (hφ : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ φ) (V : ℝ → ℝ) :=
  covectorStress g (scalarZeroForm φ hφ).exteriorDerivative (V ∘ φ)

/-- The geometric wave operator on a genuine scalar function. -/
def scalarWave (g : PseudoRiemannianMetric I₀ M) (D : Conn) (φ : M → ℝ) (hφ : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ φ) (p : M) : ℝ :=
  g.metricTrace p (covariantOneForm D (scalarZeroForm φ hφ).exteriorDerivative p)

/-- The standard scalar field stress-energy identity, on the genuine
Lorentzian or pseudo-Riemannian manifold, in any finite dimension:
div T = (□φ - V'(φ)) dφ. -/
theorem scalarStress_divergence (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (ht : D.torsion = 0)
    (φ : M → ℝ) (hφ : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ φ) (V : ℝ → ℝ)
    (hV : ContDiff ℝ ∞ V) (p : M) (w : TangentSpace I₀ p) :
    let hU : MDiffAt (V ∘ φ) p :=
      ((hV.differentiable (by simp) (φ p)).mdifferentiableAt).comp p (hφ.mdifferentiableAt (by simp))
    bilinearDivergence g D (scalarStress g φ hφ V) p
        (covectorStress_differentiable g D hc _ _ p hU) w =
      (scalarWave g D φ hφ p - deriv V (φ p)) * mvfderiv I₀ φ p w := by
  dsimp only
  let A := (scalarZeroForm φ hφ).exteriorDerivative
  unfold scalarStress
  have hU : MDiffAt (V ∘ φ) p :=
    ((hV.differentiable (by simp) (φ p)).mdifferentiableAt).comp p (hφ.mdifferentiableAt (by simp))
  rw [covectorStress_divergence g D hc _ _ p hU w]
  have hs : (covariantOneForm D A p).flip w = covariantOneForm D A p w := by
    ext t
    exact scalarHessian_symmetric D ht φ hφ p t w
  rw [hs,scalarZeroForm_differential]
  have hder : mvfderiv I₀ (V ∘ φ) p w = deriv V (φ p) * mvfderiv I₀ φ p w := by
    rw [mvfderiv_comp_apply (g := V) (f := φ) p
      ((hV.differentiable (by simp) (φ p)).mdifferentiableAt)
      (hφ.mdifferentiableAt (by simp)),mvfderiv_eq_fderiv]
    exact fderiv_eq_deriv_mul
  rw [hder]
  unfold scalarWave
  ring

end TruthMines.Core.Geometry.Lorentzian
