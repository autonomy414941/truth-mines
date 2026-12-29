module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureHessianTensorial
public import TruthMines.Core.Geometry.Lorentzian.CurvatureWaveAlgebra
public import TruthMines.Results.BlackHoleUniqueness.VacuumCurvatureWaveBianchi
public import TruthMines.Results.BlackHoleUniqueness.VacuumCurvatureWaveDivergence
public import TruthMines.Results.BlackHoleUniqueness.Defs
public import TruthMines.Core.Geometry.Lorentzian.BelRobinson

/-!
# Covariant nonlinear wave equation of actual vacuum curvature

This file states the full intrinsic curvature wave equation on an arbitrary
smooth Lorentzian four-manifold. It uses the same curvature sign and slots as
the existing chart bridge. The equation is tested in every tangent basis,
including nonorthogonal and null bases, by raising the true dual covectors.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
open TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
open TruthMines.Core.Geometry.Lorentzian.CurvatureWaveAlgebra
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuumCurvatureWave
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M

/-- The two explicit nonlinear contractions, evaluated against a fourth
tangent vector. The bracket in the first term is the commutator of the actual
tangent endomorphisms `R(s,a)` and `R(t,b)`, in that order. The explicit
coefficient and slot signs follow from the Ricci commutations below, rather
than treating the classical schematic R*R source as an assumed identity. -/
def quadraticSource (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0) (p : M) (a b c d : TangentSpace I₄ p) : ℝ :=
  let R := curvatureTensor D hs ht p
  traceContraction (g.toPseudoRiemannianMetric.musical p).symm fun s t =>
    g.form p ((2 : ℝ) • (R s a (R t b c) - R t b (R s a c)) + R s (R a b t) c) d

/-- In every basis and for every choice of local smooth fields extending its
primal vectors and raised covectors, the inverse-metric trace of the genuine
second covariant derivative equals the same pointwise quadratic source.
The other three input fields may be any smooth germs on the specified open set. -/
def WaveOnTestFields4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0) : Prop :=
  ∀ U : Set M, IsOpen U → ∀ p ∈ U,
    ∀ (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) (F G : Fin 4 → Fld),
    (∀ i, ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (F i q)) U) → (∀ i, ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (G i q)) U) →
    (∀ i, F i p = e i) →
    (∀ i, G i p = (g.toPseudoRiemannianMetric.musical p).symm (e.coord i)) →
    ∀ (X Y Z : Fld), ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (X q)) U → ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Y q)) U → ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Z q)) U →
    ∀ d : TangentSpace I₄ p,
      (∑ i : Fin 4, g.form p (CurvatureHessian.secondOnFields D hs ht (F i) (G i) X Y Z p) d) =
        quadraticSource g D hs ht p (X p) (Y p) (Z p) d

/-- Full, unrestricted classical vacuum target; no Bianchi derivative, wave
equation, distinguished chart, or gauge condition is a hypothesis. -/
def VacuumCurvatureWave4.{u} : Prop :=
  ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
    (g : LorentzianMetric I₄ N)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : N → Type _))
    (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set N, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (_ : ∀ p : N, ricciTensor D hs ht p = 0), WaveOnTestFields4 g D hs ht

section
variable (g : LorentzianMetric I₄ M)
variable (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
variable (hg : g.toPseudoRiemannianMetric.Compatible D)
variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
variable (ht : D.torsion = 0)
variable (hR : ∀ p : M, ricciTensor D hs ht p = 0)
variable {p : M}
local notation "V" => TangentSpace I₄ p
local notation "G" => g.toPseudoRiemannianMetric
local notation "R" => curvatureTensor D hs ht p
local notation "Hess" => secondOnFields D hs ht
local notation "ε" => BelRobinson.weight
local notation "Smooth" => DivergenceHessian.Smooth
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem signedGramInv (N : SignedPointFrame g D p) (i j : Fin 4) :
    (gramFields G N.field p)⁻¹ j i = if j = i then ε i else 0 := by
  classical
  have gram : gramFields G N.field p = ChartMetricGram.gram G p N.basis := by
    ext j k
    simp [gramFields,ChartMetricGram.gram,N.value]
  rw [gram]
  have e := (raisedDual G N.basis i).symm.trans
    (BelRobinson.metric_raise_coord g N.basis N.signed i)
  have h := congrArg (fun v : V => N.basis.coord j v) e
  simpa [map_sum,map_smul,Module.Basis.coord_apply,Finsupp.single_apply,mul_ite,eq_comm] using h

include hg hR in
private theorem normalContractedSecond {U : Set M} (o : IsOpen U) (hp : p ∈ U)
    (uChart : U ⊆ (chartAt Vec4 p).source) (N : SignedPointFrame g D p)
    (S A B : Fld) (hS : Smooth S U) (hA : Smooth A U) (hB : Smooth B U) :
    ∑ i : Fin 4, ε i • Hess S (N.field i) (N.field i) A B p = 0 := by
  classical
  apply g.toPseudoRiemannianMetric.eq_of_form_eq
  intro d
  obtain ⟨K,Kval,-,Ksm⟩ := exists_normal_extension G D hg ht (chartAt Vec4 p)
    (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source Vec4 p) d
  have h := DivergenceHessian.weightedSecond g D hg hs ht hR o hp N.field
    N.basis N.value (fun i => (N.smooth i).mono uChart) N.normal S A B K hS hA hB
    (Ksm.mono uChart)
  rw [Kval] at h
  simp_rw [signedGramInv g D N] at h
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,map_zero,zero_apply]
  simpa using h

private def algebraicCurvature : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V :=
  LinearMap.mk₂ ℝ (fun s t => (R s t).toLinearMap)
    (fun s t u => by ext z; simp [map_add])
    (fun a s t => by ext z; simp [map_smul])
    (fun s t u => by ext z; simp [map_add])
    (fun a s t => by ext z; simp [map_smul])

private theorem algebraicCurvature_skew (s t : V) :
    algebraicCurvature D hs ht s t = -algebraicCurvature D hs ht t s := by
  ext z
  exact curvature_skew D (extend Vec4 s) (extend Vec4 t) (extend Vec4 z) p

include hg hR in
private theorem normalRicci (N : SignedPointFrame g D p) (x : V) :
    ∑ i : Fin 4, ε i • R (N.basis i) x (N.basis i) = 0 := by
  classical
  apply g.toPseudoRiemannianMetric.eq_of_form_eq
  intro d
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun s t => g.form p (R s x t) d)
    (fun s t u => by simp [map_add,add_apply])
    (fun a s t => by simp [map_smul,smul_apply])
    (fun s t u => by simp [map_add,add_apply])
    (fun a s t => by simp [map_smul,smul_apply])
  have tr := trace_loweredRiemann G D hs ht hg p x d
  rw [hR p] at tr
  simp only [zero_apply,neg_zero] at tr
  change traceContraction (g.toPseudoRiemannianMetric.musical p).symm.toLinearMap (fun s t => B s t) = 0 at tr
  rw [TraceContraction.trace_contraction_in_basis N.basis (g.toPseudoRiemannianMetric.musical p).symm.toLinearMap B] at tr
  change (∑ i, B (N.basis i) ((g.toPseudoRiemannianMetric.musical p).symm (N.basis.coord i))) = 0 at tr
  simp_rw [BelRobinson.metric_raise_coord g N.basis N.signed] at tr
  simp only [map_smul,smul_eq_mul] at tr
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,map_zero,zero_apply]
  exact tr

set_option maxHeartbeats 800000 in
include hg hR in
private theorem normalWave {U : Set M} (o : IsOpen U) (hp : p ∈ U)
    (uChart : U ⊆ (chartAt Vec4 p).source) (N : SignedPointFrame g D p)
    (X Y Z : Fld) (hX : Smooth X U) (hY : Smooth Y U) (hZ : Smooth Z U) :
    (∑ i : Fin 4, ε i • Hess (N.field i) (N.field i) X Y Z p) =
      ∑ i : Fin 4, ε i • ((2 : ℝ) • (R (N.basis i) (X p) (R (N.basis i) (Y p) (Z p)) -
        R (N.basis i) (Y p) (R (N.basis i) (X p) (Z p))) +
        R (N.basis i) (R (X p) (Y p) (N.basis i)) (Z p)) := by
  classical
  let F := N.field
  let b := N.basis
  let K : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V := algebraicCurvature D hs ht
  have sm (i : Fin 4) : Smooth (F i) U := (N.smooth i).mono uChart
  have cy (i : Fin 4) := BianchiHessian.secondCyclic G D hg hs ht o hp
    (F i) (F i) X Y Z (sm i) (sm i) hX hY hZ
  have co₀ := normalContractedSecond g D hg hs ht hR o hp uChart N X Y Z hX hY hZ
  have co₂ := normalContractedSecond g D hg hs ht hR o hp uChart N Y X Z hY hX hZ
  have co₁ : ∑ i : Fin 4, ε i • Hess X (F i) Y (F i) Z p = 0 := by
    have e (i : Fin 4) : Hess X (F i) Y (F i) Z p = -Hess X (F i) (F i) Y Z p := by
      exact eq_neg_of_add_eq_zero_left
        (secondOnFields_skew D hs ht o hp X (F i) Y (F i) Z hX (sm i) hY (sm i) hZ)
    simp_rw [e,smul_neg,Finset.sum_neg_distrib]
    rw [co₀,neg_zero]
  have k₁ (i : Fin 4) : Hess (F i) X Y (F i) Z p =
      Hess X (F i) Y (F i) Z p + slotAction K (b i) (X p) (Y p) (b i) (Z p) := by
    have e := ricci_commutation D hs ht o hp (F i) X Y (F i) Z (sm i) hX hY (sm i) hZ
    dsimp only [riemannOnFields] at e
    simp only [F,N.value] at e
    apply sub_eq_iff_eq_add.mp at e
    rw [add_comm] at e
    simp only [F,b]
    rw [e]
    simp only [slotAction,K,algebraicCurvature,Ring.lie_def,Module.End.mul_apply,LinearMap.sub_apply,
      LinearMap.mk₂_apply,ContinuousLinearMap.coe_coe]
    abel
  have k₂ (i : Fin 4) : Hess (F i) Y (F i) X Z p =
      Hess Y (F i) (F i) X Z p + slotAction K (b i) (Y p) (b i) (X p) (Z p) := by
    have e := ricci_commutation D hs ht o hp (F i) Y (F i) X Z (sm i) hY (sm i) hX hZ
    dsimp only [riemannOnFields] at e
    simp only [F,N.value] at e
    apply sub_eq_iff_eq_add.mp at e
    rw [add_comm] at e
    simp only [F,b]
    rw [e]
    simp only [slotAction,K,algebraicCurvature,Ring.lie_def,Module.End.mul_apply,LinearMap.sub_apply,
      LinearMap.mk₂_apply,ContinuousLinearMap.coe_coe]
    abel
  have hcy : ∑ i : Fin 4, ε i • (Hess (F i) (F i) X Y Z p +
      Hess (F i) X Y (F i) Z p + Hess (F i) Y (F i) X Z p) = 0 := by
    simp_rw [cy,smul_zero,Finset.sum_const_zero]
  simp_rw [k₁,k₂,smul_add,Finset.sum_add_distrib] at hcy
  rw [co₁,co₂,zero_add,zero_add] at hcy
  have alg := contractedAlgebra K ε b (algebraicCurvature_skew D hs ht)
    (curvatureTensor_bianchi D hs ht p) (normalRicci g D hg hs ht hR N) (X p) (Y p)
  have eval := congrArg (fun L : Module.End ℝ V => L (Z p)) alg
  simp only [LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.add_apply,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,
    smul_add,Finset.sum_add_distrib] at eval
  calc
    _ = -(∑ i : Fin 4, ε i • slotAction K (b i) (X p) (Y p) (b i) (Z p) +
      ∑ i : Fin 4, ε i • slotAction K (b i) (Y p) (b i) (X p) (Z p)) := by
      exact eq_neg_of_add_eq_zero_left (by rw [←add_assoc]; exact hcy)
    _ = _ := by
      rw [eval]
      simp only [K,algebraicCurvature,LinearMap.mk₂_apply,ContinuousLinearMap.coe_coe,two_smul,
        smul_add,Finset.sum_add_distrib]
      rfl

set_option maxHeartbeats 800000 in
private theorem quadraticSource_signed (N : SignedPointFrame g D p) (a b c d : V) :
    quadraticSource g D hs ht p a b c d =
      ∑ i : Fin 4, ε i * g.form p ((2 : ℝ) • (R (N.basis i) a (R (N.basis i) b c) -
        R (N.basis i) b (R (N.basis i) a c)) + R (N.basis i) (R a b (N.basis i)) c) d := by
  classical
  let Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun s t => g.form p ((2 : ℝ) • (R s a (R t b c) - R t b (R s a c)) + R s (R a b t) c) d)
    (fun s t u => by simp only [map_add,add_apply,map_smul,smul_apply,map_sub,sub_apply,smul_eq_mul]; ring)
    (fun k s t => by simp only [map_add,add_apply,map_smul,smul_apply,map_sub,sub_apply,smul_eq_mul]; ring)
    (fun s t u => by simp only [map_add,add_apply,map_smul,smul_apply,map_sub,sub_apply,smul_eq_mul]; ring)
    (fun k s t => by simp only [map_add,add_apply,map_smul,smul_apply,map_sub,sub_apply,smul_eq_mul]; ring)
  change traceContraction (g.toPseudoRiemannianMetric.musical p).symm.toLinearMap (fun s t => Q s t) = _
  rw [TraceContraction.trace_contraction_in_basis N.basis (g.toPseudoRiemannianMetric.musical p).symm.toLinearMap Q]
  change (∑ i, Q (N.basis i) ((g.toPseudoRiemannianMetric.musical p).symm (N.basis.coord i))) = _
  simp_rw [BelRobinson.metric_raise_coord g N.basis N.signed,map_smul,smul_eq_mul]
  rfl

end

/-- The genuine Levi-Civita curvature of every smooth, Ricci-flat Lorentzian
four-manifold obeys the nonlinear vacuum curvature wave equation in every
tangent basis, with no normal-frame, chart, or gauge assumption on the tests. -/
theorem vacuum_curvature_wave : VacuumCurvatureWave4 := by
  intro M _ _ _ g D hg ht hs hR U o p hp e F J hF hJ valF valJ X Y Z hX hY hZ d
  classical
  obtain ⟨N⟩ := signedPointFrame_nonempty g D hg ht p
  let W := U ∩ (chartAt Vec4 p).source
  have oW : IsOpen W := o.inter (chartAt Vec4 p).open_source
  have pW : p ∈ W := ⟨hp,mem_chart_source Vec4 p⟩
  have wu : W ⊆ U := inter_subset_left
  have wc : W ⊆ (chartAt Vec4 p).source := inter_subset_right
  have hreg := ManifoldCurvatureDerivative.riemannOnFields_mdifferentiableAt g.toPseudoRiemannianMetric D hg ht
    (chartAt Vec4 p) (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source Vec4 p)
  obtain ⟨B,hB⟩ := exists_directionBilinear D hs ht hreg oW pW X Y Z (hX.mono wu) (hY.mono wu) (hZ.mono wu)
  let L : TangentSpace I₄ p →ₗ[ℝ] TangentSpace I₄ p →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun s t => g.form p (B s t) d)
      (fun s t u => by simp [map_add,add_apply])
      (fun a s t => by simp [map_smul,smul_apply])
      (fun s t u => by simp [map_add,add_apply])
      (fun a s t => by simp [map_smul,smul_apply])
  let raise := (g.toPseudoRiemannianMetric.musical p).symm.toLinearMap
  have tr := (TraceContraction.trace_contraction_in_basis e raise L).symm.trans
    (TraceContraction.trace_contraction_in_basis N.basis raise L)
  have n (i : Fin 4) : L (N.basis i) (raise (N.basis.coord i)) =
      BelRobinson.weight i * g.form p (secondOnFields D hs ht (N.field i) (N.field i) X Y Z p) d := by
    change L (N.basis i) ((g.toPseudoRiemannianMetric.musical p).symm (N.basis.coord i)) = _
    rw [BelRobinson.metric_raise_coord g N.basis N.signed,map_smul,smul_eq_mul]
    change _ * g.form p (B (N.basis i) (N.basis i)) d = _
    rw [← N.value i, hB (N.field i) (N.field i) ((N.smooth i).mono wc) ((N.smooth i).mono wc)]
  have a (i : Fin 4) : L (e i) (raise (e.coord i)) =
      g.form p (secondOnFields D hs ht (F i) (J i) X Y Z p) d := by
    change g.form p (B (e i) ((g.toPseudoRiemannianMetric.musical p).symm (e.coord i))) d = _
    rw [←valF i,←valJ i,hB (F i) (J i) ((hF i).mono wu) ((hJ i).mono wu)]
  simp_rw [a,n] at tr
  have wave := normalWave g D hg hs ht hR oW pW wc N X Y Z (hX.mono wu) (hY.mono wu) (hZ.mono wu)
  have wt := congrArg (fun z : TangentSpace I₄ p => g.form p z d) wave
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] at wt
  rw [tr,wt,←quadraticSource_signed g D hs ht N]

end TruthMines.BlackHoleUniqueness.ManifoldVacuumCurvatureWave
