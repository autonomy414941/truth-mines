module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.CovectorStress
public import TruthMines.Core.Geometry.Lorentzian.KillingTransport.Prolongation
import Mathlib.Tactic.Ring

/-! # The intrinsic Komar two-form and its Ricci source

For a genuine smooth Killing vector, the lowered covariant derivative
is one half of the exterior derivative of the actual lowered one-form.
The divergence is the negative Ricci contraction in the repository's
curvature convention. No vacuum or cosmological equation is assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle Filter IsManifold Finset
open scoped ContDiff Manifold Topology BigOperators Matrix
namespace TruthMines.Core.Geometry.Lorentzian

open TruthMines.Core.AlgebraicGeometry.Hodge SpacelikeMarking CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
variable (g : PseudoRiemannianMetric I₀ M) (D : Conn)
variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
  (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
variable (hc : g.Compatible D) (ht : D.torsion = 0)

/-- A genuine smooth tangent field lowered by the actual metric, as a
smooth native real one-form. -/
def metricLowerOneForm (g : PseudoRiemannianMetric I₀ M) (K : Fld) (hK : ContMDiff I₀ (I₀).tangent ∞ (T% K)) :
    CoefficientSmoothForm E M ℝ 1 := by
  let A : CoefficientFormField E M ℝ 1 := fun q =>
    ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1) (g.form q (K q))
  refine ⟨A, ?_⟩
  intro p
  let c := chartAt E p
  have hc' : c ∈ IsManifold.maximalAtlas I₀ ∞ M := chart_mem_maximalAtlas p
  let B := bilinearInChart c (fun q => g.form q)
  let V := fun x => AtlasConnection.coordinateVelocity c K (c.symm x)
  have hB := bilinearInChart_smooth c hc' (fun q => g.form q) g.smooth_form
  have hV : ContDiffOn ℝ ∞ V c.target := by
    intro x hx
    have hh := AtlasConnection.coordinateVelocity_smooth c hc' (c.map_target hx) K (hK (c.symm x))
    exact (contMDiffAt_iff_contDiffAt.mp (hh.comp x
      (contMDiffAt_symm_of_mem_maximalAtlas hc' hx))).contDiffWithinAt
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  have h := L.contDiff.comp_contDiffOn (hB.clm_apply hV)
  refine h.congr ?_
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  let q := c.symm x
  have hq : q ∈ c.source := c.map_target hx
  have hJ : (mfderiv I₀ I₀ c q).inverse (V x) = K q :=
    (AtlasChart.deriv_invertible c hc' hq).inverse_apply_self (K q)
  have hI : (mfderiv I₀ I₀ c q).inverse (v 0) =
      mfderiv I₀ I₀ (c.symm : E → M) x (v 0) := by
    apply (AtlasChart.deriv_invertible c hc' hq).injective
    rw [(AtlasChart.deriv_invertible c hc' hq).self_apply_inverse]
    exact (DFunLike.congr_fun ((mdifferentiable_chart p).comp_symm_deriv hx) (v 0)).symm
  have hLv : L (B x (V x)) v = B x (V x) (v 0) := by
    change (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (B x (V x))) v = _
    simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  simp only [chartForm_apply,A,ContinuousAlternatingMap.ofSubsingleton_apply_apply,Function.comp_apply]
  rw [hLv]
  change g.form q (K q) (mfderiv I₀ I₀ (c.symm : E → M) x (v 0)) =
    g.form q ((mfderiv I₀ I₀ c q).inverse (V x)) ((mfderiv I₀ I₀ c q).inverse (v 0))
  rw [hJ,hI]

theorem metricLowerOneForm_apply (g : PseudoRiemannianMetric I₀ M) (K : Fld) (hK : ContMDiff I₀ (I₀).tangent ∞ (T% K))
    (p : M) (u : TangentSpace I₀ p) :
    formOne (metricLowerOneForm g K hK) p u = g.form p (K p) u := by
  rw [formOne_apply]
  change (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (g.form p (K p))) ![u] = _
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  rfl

/-- The actual Komar antisymmetric tensor, ∇u K paired with v. -/
def komarBilin (g : PseudoRiemannianMetric I₀ M) (D : Conn) (K : Fld) (p : M) : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  (g.form p).comp (D K p)

theorem komarBilin_skew (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (ht : D.torsion = 0) (K : Fld) (hK : ContMDiff I₀ (I₀).tangent ∞ (T% K))
    (hk : g.IsIntrinsicKillingOn K Set.univ) (p : M) (u v : TangentSpace I₀ p) :
    komarBilin g D K p u v = -komarBilin g D K p v u := by
  have md : ∀ p ∈ (Set.univ : Set M), MDiffAt (T% K) p :=
    fun p _ => (hK p).mdifferentiableAt (by simp)
  have h := (g.isIntrinsicKillingOn_iff_deformation D hc ht K Set.univ md).1 hk p trivial
  have e := DFunLike.congr_fun (DFunLike.congr_fun h u) v
  change g.form p (D K p u) v + g.form p (D K p v) u = 0 at e
  exact eq_neg_of_add_eq_zero_left e

/-- The actual covariant derivative of the metric lowering is the lowering
of the actual connection derivative, by metric compatibility. -/
theorem metricLowerOneForm_covariant (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (K : Fld) (hK : ContMDiff I₀ (I₀).tangent ∞ (T% K))
    (p : M) (t u : TangentSpace I₀ p) :
    covariantOneForm D (metricLowerOneForm g K hK) p t u = komarBilin g D K p t u := by
  let Y := extend E u
  have hY : MDiffAt (T% Y) p := mdifferentiableAt_extend I₀ E u
  have h := covariantOneForm_apply D (metricLowerOneForm g K hK) p Y hY t
  have hm := hc p K Y ((hK p).mdifferentiableAt (by simp)) hY t
  have e : (fun q => formOne (metricLowerOneForm g K hK) q (Y q)) = g.pairField K Y := by
    funext q
    exact metricLowerOneForm_apply g K hK q (Y q)
  rw [e,metricLowerOneForm_apply] at h
  change mvfderiv I₀ (g.pairField K Y) p t =
    g.form p (D K p t) (Y p) + g.form p (D Y p t) (K p) at hm
  rw [hm,g.symmetric p (D Y p t) (K p)] at h
  simp only [komarBilin,ContinuousLinearMap.comp_apply,Y,extend_apply_self] at h ⊢
  linarith only [h]

/-- The Komar tensor is exactly one half of the exterior derivative of the
native metric-dual one-form of the Killing field. -/
theorem komarBilin_eq_half_exterior (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (ht : D.torsion = 0) (K : Fld) (hK : ContMDiff I₀ (I₀).tangent ∞ (T% K))
    (hk : g.IsIntrinsicKillingOn K Set.univ) (p : M) (u v : TangentSpace I₀ p) :
    (metricLowerOneForm g K hK).exteriorDerivative.field p ![u,v] =
      2 * komarBilin g D K p u v := by
  rw [exteriorDerivative_one_eq_covariant D ht,
    metricLowerOneForm_covariant g D hc,metricLowerOneForm_covariant g D hc,
    komarBilin_skew g D hc ht K hK hk p v u]
  ring


/-- The intrinsic derivative of a smooth Killing field gives a genuinely
differentiable covariant tensor; no regularity of its entries is assumed
separately. -/
theorem komarBilin_differentiable (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
    (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (K : Fld) (hK : ContMDiff I₀ (I₀).tangent ∞ (T% K))
    (p : M) : BilinearDifferentiableAt (komarBilin g D K) p := by
  intro Y Z hY hZ
  have hd := covAction_mdifferentiable D isOpen_univ (hs Set.univ isOpen_univ)
    (p := p) trivial K hK.contMDiffOn
  exact g.pairField_mdifferentiableAt (along D Y K) Z p (hd.clm_bundle_apply hY) hZ

/-- Differentiate the genuine Komar tensor using metric compatibility and
Killing transport, on actual locally smooth test fields. -/
theorem komarBilin_covariant_on_fields (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
    (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (hc : g.Compatible D) (ht : D.torsion = 0) (K : Fld)
    (hK : ContMDiff I₀ (I₀).tangent ∞ (T% K)) (hk : g.IsIntrinsicKillingOn K Set.univ)
    (X Y Z : Fld) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : MDiffAt (T% Z) p) :
    bilinearCovariantDerivative D (komarBilin g D K) p
      (komarBilin_differentiable g D hs K hK p) (Y p) (Z p) (X p) =
      g.form p (curvatureTensor D hs ht p (X p) (K p) (Y p)) (Z p) := by
  let A := along D Y K
  have hy := ((hY p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hd := covAction_mdifferentiable D isOpen_univ (hs Set.univ isOpen_univ)
    (p := p) trivial K hK.contMDiffOn
  have hA : MDiffAt (T% A) p := hd.clm_bundle_apply hy
  have hm := hc p A Z hA hZ (X p)
  have hkU : g.IsIntrinsicKillingOn K U :=
    ⟨fun q hq => hk.1 q trivial,fun q hq => hk.2 q trivial⟩
  have e := KillingTransport.killing_second_covariant_derivative g D hs hc ht K X Y
    hU hp hK.contMDiffOn hkU hX hY
  rw [bilinearCovariantDerivative_apply D (komarBilin g D K) p _ Y Z hy hZ]
  change mvfderiv I₀ (g.pairField A Z) p (X p) -
    g.form p (D K p (D Y p (X p))) (Z p) -
    g.form p (A p) (D Z p (X p)) = _
  change mvfderiv I₀ (g.pairField A Z) p (X p) =
    g.form p (D A p (X p)) (Z p) + g.form p (D Z p (X p)) (A p) at hm
  rw [hm,g.symmetric p (D Z p (X p)) (A p),← e]
  simp only [KillingTransport.secondCovariant, map_sub,sub_apply]
  change _ = g.form p (D A p (X p)) (Z p) - g.form p (D K p (D Y p (X p))) (Z p)
  ring

/-- The exact curvature formula for the actual covariant derivative of the
Komar form, in arbitrary tangent directions. -/
theorem komarBilin_covariant (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
    (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (hc : g.Compatible D) (ht : D.torsion = 0) (K : Fld)
    (hK : ContMDiff I₀ (I₀).tangent ∞ (T% K)) (hk : g.IsIntrinsicKillingOn K Set.univ)
    (p : M) (t u v : TangentSpace I₀ p) :
    bilinearCovariantDerivative D (komarBilin g D K) p
      (komarBilin_differentiable g D hs K hK p) u v t =
      g.form p (curvatureTensor D hs ht p t (K p) u) v := by
  obtain ⟨s,hs',hX⟩ := exists_contMDiffOn_extend (k := ∞) I₀ E t
  obtain ⟨r,hr,hY⟩ := exists_contMDiffOn_extend (k := ∞) I₀ E u
  let U := interior s ∩ interior r
  have hU : IsOpen U := isOpen_interior.inter isOpen_interior
  have hp : p ∈ U := ⟨mem_interior_iff_mem_nhds.mpr hs',mem_interior_iff_mem_nhds.mpr hr⟩
  have ht' : CMDiff[U] ∞ (T% (extend E t)) := hX.mono (inter_subset_left.trans interior_subset)
  have hu : CMDiff[U] ∞ (T% (extend E u)) := hY.mono (inter_subset_right.trans interior_subset)
  have e := komarBilin_covariant_on_fields g D hs hc ht K hK hk
    (extend E t) (extend E u) (extend E v) hU hp ht' hu (mdifferentiableAt_extend I₀ E v)
  simpa only [extend_apply_self] using e

/-- The Komar divergence is exactly the negative of the Ricci source in the
fixed convention `Ric(z,y)=tr(x ↦ R(x,y)z)`. The statement is valid for all
smooth Killing fields on all nondegenerate signatures, without Einstein's
field equation or an assumed current conservation. -/
theorem komarBilin_divergence (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
    (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (hc : g.Compatible D) (ht : D.torsion = 0) (K : Fld)
    (hK : ContMDiff I₀ (I₀).tangent ∞ (T% K)) (hk : g.IsIntrinsicKillingOn K Set.univ)
    (p : M) (v : TangentSpace I₀ p) :
    bilinearDivergence g D (komarBilin g D K) p
      (komarBilin_differentiable g D hs K hK p) v = -ricciTensor D hs ht p v (K p) := by
  classical
  let L : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
    (LinearMap.mk₂ ℝ (fun a b => g.form p (curvatureTensor D hs ht p a (K p) b) v)
      (fun a a' b => by simp)
      (fun c a b => by simp)
      (fun a b b' => by simp)
      (fun c a b => by simp)).toContinuousBilinearMap
  have e : (bilinearCovariantDerivative D (komarBilin g D K) p
      (komarBilin_differentiable g D hs K hK p)).flip v = L.flip := by
    ext a b
    simpa only [ContinuousLinearMap.flip_apply,L,LinearMap.toContinuousBilinearMap_apply,LinearMap.mk₂_apply]
      using komarBilin_covariant g D hs hc ht K hK hk p b a v
  change g.metricTrace p ((bilinearCovariantDerivative D (komarBilin g D K) p
    (komarBilin_differentiable g D hs K hK p)).flip v) = _
  rw [e]
  rw [g.metricTrace_flip]
  change traceContraction (g.musical p).symm (fun a b => L a b) = _
  have hL : (fun a b => L a b) = fun a b => (loweredRiemann g D hs ht p).eval a (K p) b v := by
    funext a b
    change g.form p (curvatureTensor D hs ht p a (K p) b) v = _
    rw [loweredRiemann_eval]
  rw [hL, trace_loweredRiemann g D hs ht hc]

end TruthMines.Core.Geometry.Lorentzian
