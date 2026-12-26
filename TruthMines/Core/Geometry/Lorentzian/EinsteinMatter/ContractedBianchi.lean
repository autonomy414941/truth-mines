/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.RicciDerivative
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.RicciSymmetry
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.DifferentialBianchi
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.NormalFrame
public import TruthMines.Core.Geometry.Lorentzian.HarmonicGaugeAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The twice-contracted Bianchi identity for genuine Lorentzian curvature

The actual Ricci derivative is the trace of the actual curvature
derivative. Extend an arbitrary tangent basis normally at one point;
the metric and inverse Gram matrix have zero first jet there. Contract
the proven differential Bianchi identity and the metric skew symmetry
with this actual inverse matrix. The resulting vanishing Einstein
divergence uses no vacuum or field equation and holds in every finite
dimension and any nondegenerate metric signature.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle Finset
open scoped Manifold ContDiff Topology BigOperators Matrix

namespace TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse-metric trace in an arbitrary actual tangent basis. -/
theorem metricTrace_eq_inverseGram_sum (g : PseudoRiemannianMetric I₀ M) (p : M) (b : Module.Basis ι ℝ (TangentSpace I₀ p))
    (B : (TangentSpace I₀ p) →L[ℝ] (TangentSpace I₀ p) →L[ℝ] ℝ) :
    g.metricTrace p B = ∑ i, ∑ j, (ChartMetricGram.gram g p b)⁻¹ i j * B (b i) (b j) := by
  classical
  let G := ChartMetricGram.gram g p b
  have hG : G.IsSymm := by
    ext i j
    exact g.symmetric p _ _
  have hi (i j : ι) : G⁻¹ j i = G⁻¹ i j := hG.inv.apply i j
  have raise (i : ι) : (g.musical p).symm (b.coord i) = ∑ j, G⁻¹ j i • b j := by
    let w := (g.musical p).symm (b.coord i)
    have pair (v : (TangentSpace I₀ p)) : g.form p w v = b.repr v i :=
      congrArg (fun l : Module.Dual ℝ (TangentSpace I₀ p) => l v) ((g.musical p).apply_symm_apply (b.coord i))
    have coeff (j : ι) : b.repr w j = G⁻¹ j i := by
      have h := congrFun (ChartMetricGram.raise_components g p b w) j
      change (∑ a, G⁻¹ j a * g.form p w (b a)) = b.repr w j at h
      simp_rw [pair] at h
      simpa [Module.Basis.repr_self,Finsupp.single_apply,mul_ite] using h.symm
    exact (b.sum_repr w).symm.trans (Finset.sum_congr rfl fun j _ =>
      congrArg (· • b j) (coeff j))
  rw [g.metricTrace_in_basis p b]
  apply Finset.sum_congr rfl
  intro i _
  rw [raise i,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => congrArg (· * B (b i) (b j)) (hi i j)

end TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric

namespace TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M

/-- The actual inverse-metric trace commutes with differentiation in a
normal extension of a true tangent frame. This statement uses only the
actual field regularity and the induced derivative on those extensions. -/
theorem metricTrace_rate_normalFrame (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hc : g.Compatible D) (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    {p : M} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I₀ p)) (F : ι → Fld)
    (hb : ∀ i, F i p = b i) (hF : ∀ i, MDiffAt (T% (F i)) p)
    (hz : ∀ i, D (F i) p = 0) (t : TangentSpace I₀ p)
    (hK : ∀ i j, MDiffAt (fun q => K q (F i q) (F j q)) p)
    (hRate : ∀ i j, mvfderiv I₀ (fun q => K q (F i q) (F j q)) p t =
      SpacelikeMarking.covariantSecondFormAt D K p t (b i) (b j)) :
    MDiffAt (fun q => g.metricTrace q (K q)) p ∧
    mvfderiv I₀ (fun q => g.metricTrace q (K q)) p t =
      ∑ i, ∑ j, (ChartMetricGram.gram g p b)⁻¹ i j *
        SpacelikeMarking.covariantSecondFormAt D K p t (b i) (b j) := by
  classical
  let G : M → Matrix ι ι ℝ := fun q i j => g.form q (F i q) (F j q)
  let P (i j : ι) (q : M) := K q (F i q) (F j q)
  let A (i j : ι) : M → ℝ := fun q => (G q)⁻¹ i j
  let C (i j : ι) : M → ℝ := fun _ => (ChartMetricGram.gram g p b)⁻¹ i j
  have hGp : G p = ChartMetricGram.gram g p b := by
    ext i j
    simp [G,ChartMetricGram.gram,hb]
  obtain ⟨hnear,hjet⟩ := NormalFrame.moving_frame_metric g D hc b F hb hF hz
  have hP (i j : ι) : MDiffAt (P i j) p := hK i j
  have hScal : (fun q => g.metricTrace q (K q)) =ᶠ[𝓝 p] (∑ i, ∑ j, A i j * P i j) := by
    filter_upwards [hnear] with q hq
    obtain ⟨B,hB⟩ := hq
    have hGq : ChartMetricGram.gram g q B = G q := by
      ext i j; simp [G,ChartMetricGram.gram,hB]
    change g.metricTrace q (K q) = _
    rw [g.metricTrace_eq_inverseGram_sum q B (K q),hGq]
    simp only [hB,Finset.sum_apply,Pi.mul_apply,A,P]
  have hsame (i j : ι) : ScalarFirstJet.Same I₀ p (A i j) (C i j) := by
    have h := ScalarFirstJet.Same.const_of_zero (hjet i j)
    change ScalarFirstJet.Same I₀ p (A i j) (fun _ => (G p)⁻¹ i j) at h
    rw [hGp] at h
    exact h
  have hsum : ScalarFirstJet.Same I₀ p (∑ i, ∑ j, A i j * P i j)
      (∑ i, ∑ j, C i j * P i j) :=
    ScalarFirstJet.Same.sum fun i => ScalarFirstJet.Same.sum fun j =>
      (hsame i j).mul (ScalarFirstJet.Same.self (hP i j))
  have htotal := (ScalarFirstJet.Same.of_eventually hScal hsum.differentiable_left).trans hsum
  refine ⟨htotal.differentiable_left, ?_⟩
  have dP (i j : ι) : mvfderiv I₀ (P i j) p t = SpacelikeMarking.covariantSecondFormAt D K p t (b i) (b j) := by
    exact hRate i j
  rw [htotal.derivative t]
  have dterm (i j : ι) : MDiffAt (C i j * P i j) p := mdifferentiableAt_const.mul (hP i j)
  rw [ScalarFirstJet.rate_sum _ (fun i => MDifferentiableAt.sum fun j _ => dterm i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ScalarFirstJet.rate_sum _ (dterm i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [mvfderiv_mul (show MDiffAt (C i j) p from mdifferentiableAt_const) (hP i j)]
  simp only [C,mvfderiv_const,ContinuousLinearMap.zero_apply,smul_zero,add_zero,zero_add,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,dP]

/-- Metric trace commutes with the actual covariant derivative of Ricci.
A point-normal extension of a true frame supplies the varying inverse
Gram matrix and its zero first jet. -/
theorem scalarCurvature_rate_normalFrame (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0) (hc : g.Compatible D) {p : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I₀ p)) (F : ι → Fld)
    (hb : ∀ i, F i p = b i) (hF : ∀ i, MDiffAt (T% (F i)) p)
    (hz : ∀ i, D (F i) p = 0) (t : (TangentSpace I₀ p)) :
    MDiffAt (fun q => g.scalarCurvature q D hs ht) p ∧ mvfderiv I₀ (fun q => g.scalarCurvature q D hs ht) p t =
      ∑ i, ∑ j, (ChartMetricGram.gram g p b)⁻¹ i j * (SpacelikeMarking.covariantSecondFormAt D (ricciTensor D hs ht)) p t (b i) (b j) := by
  refine metricTrace_rate_normalFrame g D hc (ricciTensor D hs ht) b F hb hF hz t
    (fun i j => (ricciRate_trace D hs ht (F i) (F j) (hF i) (hF j) t).1) ?_
  intro i j
  have h := ricciRate_eqAt D hs ht (F i) (F j) (hF i) (hF j) t
  simpa only [ricciRate,hb,hz,zero_apply,map_zero,sub_zero] using h.symm

/-- The genuine twice-contracted Bianchi identity in any chosen tangent
basis, evaluated on each of its vectors. The tensorial final slot is
handled below to yield the actual full divergence. -/
theorem twice_contracted_bianchi_in_basis (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0) (hc : g.Compatible D) {p : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I₀ p)) (j : ι) :
    MDiffAt (fun q => g.scalarCurvature q D hs ht) p ∧
      2 * (∑ e, ∑ i, (ChartMetricGram.gram g p b)⁻¹ e i * (SpacelikeMarking.covariantSecondFormAt D (ricciTensor D hs ht)) p (b i) (b e) (b j)) =
        mvfderiv I₀ (fun q => g.scalarCurvature q D hs ht) p (b j) := by
  classical
  let c := chartAt E p
  have hc' : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source E p
  choose F val normal smooth using
    (fun i : ι => NormalFrame.exists_normal_extension D c hc' hp (b i))
  have df (i : ι) : MDiffAt (T% (F i)) p :=
    ((smooth i p hp).contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  let Q (t b₀ i j : ι) :=
    covariantCurvatureEndomorphism D hs ht (F i) (F j) (F b₀) p (b t)
  let dR (t a b₀ i j : ι) := b.coord a (Q t b₀ i j)
  let L (t e b₀ i j : ι) := g.form p (Q t b₀ i j) (b e)
  let k (a b₀ : ι) := (ChartMetricGram.gram g p b)⁻¹ a b₀
  let T (e t j : ι) := (SpacelikeMarking.covariantSecondFormAt D (ricciTensor D hs ht)) p (b t) (b e) (b j)
  have symG : (ChartMetricGram.gram g p b).IsSymm := by ext a b₀; exact g.symmetric p _ _
  have sym (a b₀ : ι) : k a b₀ = k b₀ a := symG.inv.apply b₀ a
  have raised (t a b₀ i j : ι) : dR t a b₀ i j = ∑ e, k a e * L t e b₀ i j :=
    (congrFun (ChartMetricGram.raise_components g p b (Q t b₀ i j)) a).symm
  have hQ (t b₀ i j : ι) : Q t b₀ i j =
      D (riemannOnFields D hs ht (F i) (F j) (F b₀)) p (b t) := by
    unfold Q
    rw [covariantCurvatureEndomorphism_apply,normal i,normal j,normal b₀]
    simp
  have skew (t e b₀ i j : ι) : L t e b₀ i j = -L t b₀ e i j := by
    let U := riemannOnFields D hs ht (F i) (F j) (F b₀)
    let W := riemannOnFields D hs ht (F i) (F j) (F e)
    have dU : MDiffAt (T% U) p := riemannOnFields_mdifferentiableAt D hs ht _ _ _ (df i) (df j) (df b₀)
    have dW : MDiffAt (T% W) p := riemannOnFields_mdifferentiableAt D hs ht _ _ _ (df i) (df j) (df e)
    have hsk : g.pairField U (F e) = -g.pairField W (F b₀) := by
      funext q
      exact curvatureTensor_metric_skew g D hc hs ht q _ _ _ _
    have h := congrArg (fun f : M → ℝ => mvfderiv I₀ f p (b t)) hsk
    rw [mvfderiv_neg,neg_apply] at h
    change mfderiv I₀ 𝓘(ℝ,ℝ) (g.pairField U (F e)) p (b t) =
      -mfderiv I₀ 𝓘(ℝ,ℝ) (g.pairField W (F b₀)) p (b t) at h
    rw [hc p U (F e) dU (df e) (b t),hc p W (F b₀) dW (df b₀) (b t)] at h
    change g.form p (D U p (b t)) (F e p) +
      g.form p (D (F e) p (b t)) (U p) =
        -(g.form p (D W p (b t)) (F b₀ p) + g.form p (D (F b₀) p (b t)) (W p)) at h
    rw [normal e,normal b₀] at h
    simpa only [L,hQ,U,W,val,ContinuousLinearMap.zero_apply,map_zero,zero_apply,add_zero] using h
  have tr (t e j : ι) : (∑ i, dR t i e i j) = T e t j := by
    obtain ⟨_,A,hA,htr⟩ := ricciRate_trace D hs ht (F e) (F j) (df e) (df j) (b t)
    have eq := ricciRate_eqAt D hs ht (F e) (F j) (df e) (df j) (b t)
    rw [val e,val j,htr] at eq
    rw [show T e t j = LinearMap.trace ℝ (TangentSpace I₀ p) A from eq,LinearMap.trace_eq_matrix_trace ℝ b]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
    change b.coord i (Q t e i j) = b.coord i (A (b i))
    rw [← val i,hA (F i) (df i)]
  have swap (t a b₀ i j : ι) : dR t a b₀ i j = -dR t a b₀ j i := by
    let U := riemannOnFields D hs ht (F i) (F j) (F b₀)
    let W := riemannOnFields D hs ht (F j) (F i) (F b₀)
    have dW : MDiffAt (T% W) p := riemannOnFields_mdifferentiableAt D hs ht _ _ _ (df j) (df i) (df b₀)
    have he : U = (-1 : ℝ) • W := by
      funext q
      change (curvatureTensor D hs ht) q (F i q) (F j q) (F b₀ q) = (-1 : ℝ) • (curvatureTensor D hs ht) q (F j q) (F i q) (F b₀ q)
      rw [neg_one_smul]
      exact curvature_skew D (extend E (F i q)) (extend E (F j q)) (extend E (F b₀ q)) q
    have hd : D U p = -D W p := by
      rw [he,D.isCovariantDerivativeOnUniv.smul_const (-1) dW,neg_one_smul]
    simp only [dR,hQ]
    change b.coord a (D U p (b t)) = -b.coord a (D W p (b t))
    rw [hd,neg_apply,map_neg]
  have once (b₀ i j : ι) : (∑ t, dR t t b₀ i j) = T b₀ i j - T b₀ j i := by
    have cy (t : ι) : dR t t b₀ i j + dR i t b₀ j t + dR j t b₀ t i = 0 := by
      have h := CurvatureHessian.second_bianchi_on_fields D hs ht c.open_source hp
        (F t) (F i) (F j) (F b₀) (smooth t) (smooth i) (smooth j) (smooth b₀)
      have eq := congrArg (b.coord t) h
      simp only [map_add,map_zero,CurvatureHessian.firstOnFields,val] at eq
      exact eq
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) (fun t _ => cy t)
    simp only [Finset.sum_add_distrib,Finset.sum_const_zero] at h
    simp_rw [swap i _ b₀ j _] at h
    rw [Finset.sum_neg_distrib,tr,tr] at h
    linarith only [h]
  have hcon := HarmonicGaugeAlgebra.contract_second_bianchi k sym dR L T raised skew tr once j
  obtain ⟨dScal,scalar⟩ := scalarCurvature_rate_normalFrame g D hs ht hc b F val df normal (b j)
  refine ⟨dScal,?_⟩
  rw [scalar]
  exact hcon


/-- Differentiation of the trace adjustment defining the Einstein tensor.
Metric compatibility cancels the derivative of the metric in the
covariant (rather than ordinary) derivative. -/
theorem einsteinTensor_derivative_eq (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0) (hc : g.Compatible D) {p : M}
    (dScal : MDiffAt (fun q => g.scalarCurvature q D hs ht) p) (t u w : (TangentSpace I₀ p)) :
    SpacelikeMarking.covariantSecondFormAt D (fun q => g.einsteinTensor q D hs ht) p t u w =
      (SpacelikeMarking.covariantSecondFormAt D (ricciTensor D hs ht)) p t u w - (mvfderiv I₀ (fun q => g.scalarCurvature q D hs ht) p t / 2) * g.form p u w := by
  let Y := extend E u
  let Z := extend E w
  have hY : MDiffAt (T% Y) p := mdifferentiableAt_extend I₀ E u
  have hZ : MDiffAt (T% Z) p := mdifferentiableAt_extend I₀ E w
  let P : M → ℝ := fun q => (ricciTensor D hs ht) q (Y q) (Z q)
  let H : M → ℝ := (fun _ : M => (1/2 : ℝ)) * (fun q => g.scalarCurvature q D hs ht)
  let F := g.pairField Y Z
  have dp : MDiffAt P p := (ricciRate_trace D hs ht Y Z hY hZ t).1
  have dh : MDiffAt H p := mdifferentiableAt_const.mul dScal
  have df : MDiffAt F p := g.pairField_mdifferentiableAt Y Z p hY hZ
  have half_rate : mvfderiv I₀ H p t = mvfderiv I₀ (fun q => g.scalarCurvature q D hs ht) p t / 2 := by
    unfold H
    rw [mvfderiv_mul (show MDiffAt (fun _ : M => (1/2 : ℝ)) p from mdifferentiableAt_const) dScal]
    simp [mvfderiv_const,smul_eq_mul]
    ring
  have he : (fun q => g.einsteinTensor q D hs ht (Y q) (Z q)) = P - H*F := by
    funext q
    change (ricciTensor D hs ht) q (Y q) (Z q) - (g.scalarCurvature q D hs ht/2) * g.form q (Y q) (Z q) =
      (ricciTensor D hs ht) q (Y q) (Z q) - (1/2) * g.scalarCurvature q D hs ht * g.form q (Y q) (Z q)
    ring
  have metric := hc p Y Z hY hZ t
  change mvfderiv I₀ F p t = g.form p (D Y p t) (Z p) + g.form p (D Z p t) (Y p) at metric
  rw [g.symmetric p (D Z p t) (Y p)] at metric
  have eu : Y p = u := by simp [Y]
  have ew : Z p = w := by simp [Z]
  unfold SpacelikeMarking.covariantSecondFormAt SpacelikeMarking.covariantSecondFormAlong
  simp only [extend_apply_self]
  change mvfderiv I₀ (fun q => g.einsteinTensor q D hs ht (Y q) (Z q)) p t -
      g.einsteinTensor p D hs ht (D Y p t) w -
      g.einsteinTensor p D hs ht u (D Z p t) =
    (mvfderiv I₀ P p t - (ricciTensor D hs ht) p (D Y p t) w - (ricciTensor D hs ht) p u (D Z p t)) -
      (mvfderiv I₀ (fun q => g.scalarCurvature q D hs ht) p t / 2) * g.form p u w
  rw [he,mvfderiv_sub dp (dh.mul df),mvfderiv_mul dh df]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,half_rate,metric,
    PseudoRiemannianMetric.einsteinTensor,H,Pi.mul_apply,F,PseudoRiemannianMetric.pairField,eu,ew]
  ring

/-- The actual covariant divergence of the Einstein tensor vanishes,
expressed by its ordinary inverse-metric contraction in *every* tangent
basis, on *every* final tangent vector. No Einstein equation or vacuum
assumption enters the proof. -/
theorem einsteinTensor_covariant_divergence_zero (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0) (hc : g.Compatible D) {p : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I₀ p)) (w : (TangentSpace I₀ p)) :
    (∑ e, ∑ i, (ChartMetricGram.gram g p b)⁻¹ e i *
      SpacelikeMarking.covariantSecondFormAt D (fun q => g.einsteinTensor q D hs ht)
        p (b i) (b e) w) = 0 := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty|hNonempty
  · letI := hEmpty
    simp
  obtain ⟨j₀⟩ := hNonempty
  have dScal := (twice_contracted_bianchi_in_basis g D hs ht hc b j₀).1
  let dS := mvfderiv I₀ (fun q => g.scalarCurvature q D hs ht) p
  let G := ChartMetricGram.gram g p b
  let k (e i : ι) := G⁻¹ e i
  have symG : G.IsSymm := by ext i j; exact g.symmetric p _ _
  have sym (i e : ι) : k e i = k i e := symG.inv.apply i e
  choose L hL using (fun i e : ι => covariantRicci_linear_final D hs ht p (b i) (b e))
  let A : (TangentSpace I₀ p) →L[ℝ] ℝ := ∑ e, ∑ i, k e i • (L i e - (dS (b i)/2) • g.form p (b e))
  have hA (v : (TangentSpace I₀ p)) : A v =
      ∑ e, ∑ i, k e i * ((SpacelikeMarking.covariantSecondFormAt D (ricciTensor D hs ht)) p (b i) (b e) v - (dS (b i)/2)*g.form p (b e) v) := by
    simp only [A,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,smul_eq_mul,←hL]
  have hprod (i j : ι) : (∑ e, k i e * g.form p (b e) (b j)) = if i=j then 1 else 0 := by
    have h := Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp (ChartMetricGram.gram_unit g p b))
    have e := congrArg (fun B : Matrix ι ι ℝ => B i j) h
    simpa only [Matrix.mul_apply,Matrix.one_apply,k,G,ChartMetricGram.gram] using e
  have hscalar (j : ι) : (∑ e, ∑ i, k e i * ((dS (b i)/2)*g.form p (b e) (b j))) =
      dS (b j)/2 := by
    calc
      _ = ∑ i, (dS (b i)/2) * ∑ e, k i e * g.form p (b e) (b j) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro e _
        rw [sym i e]
        ring
      _ = _ := by simp_rw [hprod]; simp
  have hzero (j : ι) : A (b j) = 0 := by
    have eq := (twice_contracted_bianchi_in_basis g D hs ht hc b j).2
    rw [hA]
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    rw [hscalar j]
    change _ = 0
    linarith only [eq]
  have hlin : A.toLinearMap = 0 := by
    apply b.ext
    intro j
    exact hzero j
  have hw : A w = 0 := DFunLike.congr_fun hlin w
  simp only [einsteinTensor_derivative_eq g D hs ht hc dScal]
  exact (hA w).symm.trans hw

/-- With arbitrary constant cosmological term, the actual Einstein
equation implies vanishing covariant divergence of its left-hand side.
In particular the cosmological contribution adds no source defect. -/
theorem cosmologicalEinstein_covariant_divergence_zero (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0) (hc : g.Compatible D) {p : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : ℝ)
    (b : Module.Basis ι ℝ (TangentSpace I₀ p)) (w : (TangentSpace I₀ p)) :
    (∑ e, ∑ i, (ChartMetricGram.gram g p b)⁻¹ e i *
      SpacelikeMarking.covariantSecondFormAt D
        (fun q => g.einsteinTensor q D hs ht + Λ • g.form q)
        p (b i) (b e) w) = 0 := by
  -- The metric's entire covariant derivative is zero. Differentiation of
  -- the sum is justified by the actual differentiability proved above.
  classical
  rcases isEmpty_or_nonempty ι with hEmpty|hNonempty
  · letI := hEmpty
    simp
  obtain ⟨j₀⟩ := hNonempty
  have dScal := (twice_contracted_bianchi_in_basis g D hs ht hc b j₀).1
  have eq (t u v : (TangentSpace I₀ p)) :
      SpacelikeMarking.covariantSecondFormAt D
        (fun q => g.einsteinTensor q D hs ht + Λ • g.form q) p t u v =
      SpacelikeMarking.covariantSecondFormAt D (fun q => g.einsteinTensor q D hs ht) p t u v := by
    let Y := extend E u
    let Z := extend E v
    have hY : MDiffAt (T% Y) p := mdifferentiableAt_extend I₀ E u
    have hZ : MDiffAt (T% Z) p := mdifferentiableAt_extend I₀ E v
    let P : M → ℝ := fun q => g.einsteinTensor q D hs ht (Y q) (Z q)
    let F := g.pairField Y Z
    let H : M → ℝ := (fun _ : M => (1/2 : ℝ)) * (fun q => g.scalarCurvature q D hs ht)
    have df : MDiffAt F p := g.pairField_mdifferentiableAt Y Z p hY hZ
    have dp : MDiffAt (fun q => (ricciTensor D hs ht) q (Y q) (Z q)) p :=
      (ricciRate_trace D hs ht Y Z hY hZ t).1
    have dh : MDiffAt H p := mdifferentiableAt_const.mul dScal
    have ep : P = (fun q => (ricciTensor D hs ht) q (Y q) (Z q)) - H * F := by
      funext q
      change (ricciTensor D hs ht) q (Y q) (Z q) - (g.scalarCurvature q D hs ht/2) * g.form q (Y q) (Z q) =
        (ricciTensor D hs ht) q (Y q) (Z q) - (1/2) * g.scalarCurvature q D hs ht * g.form q (Y q) (Z q)
      ring
    have dP : MDiffAt P p := by rw [ep]; exact dp.sub (dh.mul df)
    have he : (fun q => (g.einsteinTensor q D hs ht + Λ • g.form q) (Y q) (Z q)) =
        P + (fun _ => Λ) * F := by
      funext q; simp [P,F,PseudoRiemannianMetric.pairField,smul_eq_mul]
    have metric := hc p Y Z hY hZ t
    change mvfderiv I₀ F p t = g.form p (D Y p t) (Z p) + g.form p (D Z p t) (Y p) at metric
    rw [g.symmetric p (D Z p t) (Y p)] at metric
    have eu : Y p = u := by simp [Y]
    have ev : Z p = v := by simp [Z]
    unfold SpacelikeMarking.covariantSecondFormAt SpacelikeMarking.covariantSecondFormAlong
    simp only [extend_apply_self]
    change mvfderiv I₀ (fun q => (g.einsteinTensor q D hs ht + Λ • g.form q) (Y q) (Z q)) p t -
        (g.einsteinTensor p D hs ht + Λ • g.form p) (D Y p t) v -
        (g.einsteinTensor p D hs ht + Λ • g.form p) u (D Z p t) =
      mvfderiv I₀ P p t - g.einsteinTensor p D hs ht (D Y p t) v -
        g.einsteinTensor p D hs ht u (D Z p t)
    rw [he,mvfderiv_add dP (mdifferentiableAt_const.mul df),
      mvfderiv_mul (show MDiffAt (fun _ : M => Λ) p from mdifferentiableAt_const) df]
    simp only [add_apply,smul_apply,smul_eq_mul,mvfderiv_const,zero_apply,smul_zero,
      add_zero,zero_add,metric,eu,ev]
    ring
  simp_rw [eq]
  exact einsteinTensor_covariant_divergence_zero g D hs ht hc b w

end TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
