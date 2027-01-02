/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessSmoothMetricConnection
public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Lorentzian.ChartIndex
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic

/-! # The actual intrinsic Ricci trace in genuine native charts

The projected double covariant derivative and actual tangent trace
are the original Core ChartCurvature argument, with a genuine smooth
chart of the unmodified native model. The actual Koszul identity and
existing Gram index-raising identify the connection coefficients
with the original coordinate Christoffel symbol in any finite basis.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Function
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessChart
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessConnection
variable {E H M ι:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I:ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Fintype ι]
local notation "IE" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I E (TangentSpace I : M → Type _)
variable (b:Module.Basis ι ℝ E)
private theorem projected_covariant_action (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    {p : M} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I M) (hy : MDifferentiableAt I I.tangent (fun q => TotalSpace.mk' E q (Y q)) p) (i : ι) :
    mvfderiv I c p (D Y p (field I c (b i) p)) =
      mvfderiv I (coordinateVelocity I c Y) p (field I c (b i) p) +
        connectionSymbol I b c D p (coordinateVelocity I c Y p) (b i) := by
  rw [projected_covariant_action_vec I b c hc D hp Y hy]
  rw [show mvfderiv I c p (field I c (b i) p) = b i
      from push_field I c hc _ hp]

omit [Fintype ι] [CompleteSpace E] in
private theorem coordinate_rate_component (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c)
    {p : M} (hp : p ∈ c.source) (Y : PseudoRiemannianMetric.TangentField I M)
    (hy : MDifferentiableAt I I.tangent
      (fun q => TotalSpace.mk' E q (Y q)) p) (i σ : ι) :
    b.repr (mvfderiv I (coordinateVelocity I c Y) p (field I c (b i) p)) σ =
      fderiv ℝ (fun y => b.repr (coordinateVelocity I c Y (c.symm y)) σ) (c p)
        (b i) := by
  let pr : E →L[ℝ] ℝ := (b.coord σ).toContinuousLinearMap
  let H := coordinateVelocity I c Y
  have hdH : MDifferentiableAt I IE H p :=
    coordinateVelocity_mdifferentiable I c hc hp Y hy
  have hpr : MDifferentiableAt IE 𝓘(ℝ,ℝ) pr (H p) := pr.differentiableAt.mdifferentiableAt
  have h := congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L (field I c (b i) p))
    (mvfderiv_comp p hpr hdH)
  change (mvfderiv I (pr ∘ H) p (field I c (b i) p)) =
    (mvfderiv IE pr (H p)).comp (mvfderiv I H p) (field I c (b i) p) at h
  have he : mvfderiv IE pr (H p) = pr := by
    rw [mvfderiv_eq_fderiv,pr.fderiv]
    rfl
  rw [ContinuousLinearMap.comp_apply,he] at h
  exact h.symm.trans (rate I c hc hp (pr ∘ H) _)

omit [CompleteSpace E] in
private theorem connectionSymbol_component (c : OpenPartialHomeomorph M E)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (p : M) (v : E) (i σ : ι) :
    b.repr (connectionSymbol I b c D p v (b i)) σ =
      ∑ k : ι, b.repr v k * b.repr
        (mvfderiv I c p (D (field I c (b k)) p (field I c (b i) p))) σ := by
  calc
    b.repr (connectionSymbol I b c D p v (b i)) σ =
        b.repr (connectionSymbol I b c D p (∑ k : ι, b.repr v k • b k) (b i)) σ := by
      rw [b.sum_repr]
    _ = _ := by
      let P : E →L[ℝ] ℝ := (b.coord σ).toContinuousLinearMap.comp ((connectionSymbol I b c D p).flip (b i))
      change P (∑ k : ι, b.repr v k • b k) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      change b.repr (connectionSymbol I b c D p (b.repr v k • b k) (b i)) σ = _
      simp only [map_smul,smul_apply,connectionSymbol_basis,Finsupp.smul_apply,smul_eq_mul]

/-- A genuine connection coefficient, obtained by projecting the covariant
derivative of one chart-basis field I along another. -/
def connectionCoefficient (c : OpenPartialHomeomorph M E)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : M) (σ i j : ι) : ℝ :=
  b.repr (coordinateVelocity I c (CurvatureOperator.along D (field I c (b i))
    (field I c (b j))) p) σ

/-- A second native covariant derivative in the coordinate frame; the
derivative term is the ordinary chart derivative of a genuine connection
coefficient, not an independently specified jet. -/
private theorem projected_double_covariant_action (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {p : M} (hp : p ∈ c.source) (σ i j k : ι) :
    b.repr (mvfderiv I c p (CurvatureOperator.along D (field I c (b i))
      (CurvatureOperator.along D (field I c (b j)) (field I c (b k))) p)) σ =
    fderiv ℝ (fun y => connectionCoefficient I b c D (c.symm y) σ j k) (c p)
        (b i) +
      ∑ m : ι, connectionCoefficient I b c D p m j k * connectionCoefficient I b c D p σ i m := by
  let Y := CurvatureOperator.along D (field I c (b j)) (field I c (b k))
  have hk : ContMDiffOn I I.tangent ∞
      (fun q => TotalSpace.mk' E q (field I c (b k) q)) c.source :=
    fun q hq => (field_smooth I c hc _ hq).contMDiffWithinAt
  have hdY : MDifferentiableAt I I.tangent
      (fun q => TotalSpace.mk' E q (Y q)) p :=
    (CurvatureOperator.covAction_mdifferentiable D c.open_source
      (hreg c.source c.open_source) hp _ hk).clm_bundle_apply (field_mdifferentiable I c hc _ hp)
  have h := congrArg (fun v : E => b.repr v σ) (projected_covariant_action I b c hc D hp Y hdY i)
  simp only [map_add, Finsupp.add_apply] at h
  change b.repr (mvfderiv I c p (D Y p (field I c (b i) p))) σ =
    b.repr (mvfderiv I (coordinateVelocity I c Y) p (field I c (b i) p)) σ +
      b.repr (connectionSymbol I b c D p (coordinateVelocity I c Y p) (b i)) σ at h
  rw [coordinate_rate_component I b c hc hp Y hdY i σ,connectionSymbol_component] at h
  exact h

/-- Ordinary coordinate derivative of the actual connection coefficient. -/
def connectionCoefficientRate (c : OpenPartialHomeomorph M E)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : M) (a σ i j : ι) : ℝ :=
  fderiv ℝ (fun y => connectionCoefficient I b c D (c.symm y) σ i j) (c p)
    (b a)

/-- Coordinate Ricci trace of the native curvature of a smooth torsion-free
connection, in any finite model basis. The derivative of each coefficient
is taken in the actual manifold chart. -/
theorem ricciTensor_basis (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) {p : M} (hp : p ∈ c.source) (i j : ι) :
    CurvatureOperator.ricciTensor D hreg ht p (field I c (b j) p) (field I c (b i) p) =
      ∑ a : ι, (connectionCoefficientRate I b c D p a a i j - connectionCoefficientRate I b c D p i a a j +
        ∑ k : ι, (connectionCoefficient I b c D p k i j * connectionCoefficient I b c D p a a k -
          connectionCoefficient I b c D p k a j * connectionCoefficient I b c D p a i k)) := by
  classical
  obtain ⟨bt,hb,hrepr⟩ := tangentBasis_of_chart I b c hc hp
  let R := CurvatureOperator.curvatureTensor D hreg ht p
  let op := ((R.flip (field I c (b i) p)).flip (field I c (b j) p)).toLinearMap
  change LinearMap.trace ℝ (TangentSpace I p) op = _
  rw [LinearMap.trace_eq_matrix_trace ℝ bt]
  change (∑ a : ι, LinearMap.toMatrix bt bt op a a) = _
  apply Finset.sum_congr rfl
  intro a _
  rw [LinearMap.toMatrix_apply,← Module.Basis.equivFun_apply,hrepr,hb a]
  change b.repr (mvfderiv I c p
    (R (field I c (b a) p) (field I c (b i) p) (field I c (b j) p))) a = _
  have hsm (t : ι) : ContMDiffOn I I.tangent ∞
      (fun q => TotalSpace.mk' E q (field I c (b t) q)) c.source :=
    fun q hq => (field_smooth I c hc _ hq).contMDiffWithinAt
  rw [CurvatureOperator.curvatureTensor_apply D hreg ht c.open_source hp
    (field I c (b a)) (field I c (b i)) (field I c (b j)) (hsm a) (hsm i) (hsm j)]
  have hzero : CurvatureOperator.along D
      (VectorField.mlieBracket I (field I c (b a)) (field I c (b i)))
      (field I c (b j)) p = 0 := by
    unfold CurvatureOperator.along
    rw [field_bracket I c hc _ _ hp,map_zero]
  simp only [CurvatureOperator.curvature,Pi.sub_apply,hzero,sub_zero,map_sub,Finsupp.sub_apply]
  change b.repr (mvfderiv I c p (CurvatureOperator.along D (field I c (b a))
        (CurvatureOperator.along D (field I c (b i)) (field I c (b j))) p)) a -
    b.repr (mvfderiv I c p (CurvatureOperator.along D (field I c (b i))
        (CurvatureOperator.along D (field I c (b a)) (field I c (b j))) p)) a = _
  rw [projected_double_covariant_action I b c hc D hreg hp a a i j,
    projected_double_covariant_action I b c hc D hreg hp a i a j,Finset.sum_sub_distrib]
  unfold connectionCoefficientRate
  ring

/-- The matrix of the genuine transported metric in this model basis. -/
def metricGramInChart (g:PseudoRiemannianMetric I M)(c:OpenPartialHomeomorph M E)
    (y:E):Matrix ι ι ℝ:=fun i j=>metricInChart I g c y (b i) (b j)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] in
theorem metricGramInChart_eq_gram (g:PseudoRiemannianMetric I M)(c:OpenPartialHomeomorph M E)
    {p:M}(hp:p∈c.source)(bt:Module.Basis ι ℝ (TangentSpace I p))
    (hb:∀a,bt a=field I c (b a) p):
    metricGramInChart I b g c (c p)=ChartMetricGram.gram g p bt:=by
  ext i j
  change g.form (c.symm (c p)) (field I c (b i) (c.symm (c p)))
    (field I c (b j) (c.symm (c p)))=g.form p (bt i) (bt j)
  rw [c.left_inv hp,hb i,hb j]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] in
theorem metricGramInChart_symm (g:PseudoRiemannianMetric I M)(c:OpenPartialHomeomorph M E)
    (y:E)(i j:ι):metricGramInChart I b g c y i j=metricGramInChart I b g c y j i:=
  g.symmetric _ _ _

omit [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] in
theorem metricGramRate (g:PseudoRiemannianMetric I M)(c:OpenPartialHomeomorph M E)
    (hc:IsSmoothChart I c){p:M}(hp:p∈c.source)(i j k:ι):
    g.metricRate (field I c (b i)) (field I c (b j)) (field I c (b k)) p=
      Coordinate.partialAlong b i (fun y=>metricGramInChart I b g c y j k) (c p):=
  rate I c hc hp (fun q=>g.form q (field I c (b j) q) (field I c (b k) q)) (b i)

variable [DecidableEq ι]

/-- Actual connection coefficients from Koszul and genuine tangent
Gram index raising, with the original coordinate Christoffel formula. -/
theorem connectionCoefficient_eq_christoffel (g:PseudoRiemannianMetric I M)(D:Conn)
    (hmet:g.Compatible D)(ht:D.torsion=0)(c:OpenPartialHomeomorph M E)(hc:IsSmoothChart I c)
    {p:M}(hp:p∈c.source)(k i j:ι):
    connectionCoefficient I b c D p k i j=
      Coordinate.christoffel (Coordinate.partialAlong b) (metricGramInChart I b g c) (c p) k i j:=by
  let x:=c p
  let frame:=fun a:ι=>field I c (b a)
  obtain ⟨B,hB,hr⟩:=tangentBasis_of_chart I b c hc hp
  have eqG:=metricGramInChart_eq_gram I b g c hp B hB
  let v:=D (frame j) p (frame i p)
  have lower (a:ι):2*g.form p v (B a)=
      Coordinate.partialAlong b i (fun z=>metricGramInChart I b g c z j a) x+
      Coordinate.partialAlong b j (fun z=>metricGramInChart I b g c z i a) x-
      Coordinate.partialAlong b a (fun z=>metricGramInChart I b g c z i j) x:=by
    have h:=koszul_chart I c hc g D hmet ht hp (b i) (b j) (b a)
    rw [metricGramRate I b g c hc hp,metricGramRate I b g c hc hp,metricGramRate I b g c hc hp] at h
    have hsym:(fun z=>metricGramInChart I b g c z a i)=(fun z=>metricGramInChart I b g c z i a):=
      funext fun z=>metricGramInChart_symm I b g c z a i
    rw [hsym] at h
    rw [hB]
    exact h
  have recover:=congrFun (ChartMetricGram.raise_components g p B v) k
  rw [hr] at recover
  change b.repr (mvfderiv I c p v) k=_
  rw [←recover]
  unfold Coordinate.christoffel
  change (∑a,(ChartMetricGram.gram g p B)⁻¹ k a*g.form p v (B a))=(1/2:ℝ)*∑a,
    (metricGramInChart I b g c x)⁻¹ k a*(_+_-_)
  rw [eqG,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [←lower a]
  ring

/-- The full native Ricci tensor in a genuine chart frame is the
coordinate Ricci expression of the actual metric Gram matrix. -/
theorem ricciTensor_eq_coordinateRicci (g:PseudoRiemannianMetric I M)(D:Conn)
    (hmet:g.Compatible D)(ht:D.torsion=0)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (c:OpenPartialHomeomorph M E)(hc:IsSmoothChart I c){p:M}(hp:p∈c.source)(i j:ι):
    CurvatureOperator.ricciTensor D hreg ht p (field I c (b j) p) (field I c (b i) p)=
      Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong b)
        (Coordinate.christoffel (Coordinate.partialAlong b) (metricGramInChart I b g c))) (c p) j i:=by
  have hcoeff (k a d:ι):connectionCoefficient I b c D p k a d=
      Coordinate.christoffel (Coordinate.partialAlong b) (metricGramInChart I b g c) (c p) k a d:=
    connectionCoefficient_eq_christoffel I b g D hmet ht c hc hp k a d
  have hrate (a k i j:ι):connectionCoefficientRate I b c D p a k i j=
      Coordinate.partialAlong b a (fun y=>Coordinate.christoffel (Coordinate.partialAlong b)
        (metricGramInChart I b g c) y k i j) (c p):=by
    have he:(fun y=>connectionCoefficient I b c D (c.symm y) k i j)=ᶠ[𝓝 (c p)]
        (fun y=>Coordinate.christoffel (Coordinate.partialAlong b) (metricGramInChart I b g c) y k i j):=by
      filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with y hy
      rw [connectionCoefficient_eq_christoffel I b g D hmet ht c hc (c.map_target hy),c.right_inv hy]
    exact congrArg (fun L:E→L[ℝ]ℝ=>L (b a)) he.fderiv_eq
  rw [ricciTensor_basis I b c hc D hreg ht hp]
  unfold Coordinate.ricci Coordinate.riemann
  simp_rw [hcoeff,hrate]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

end TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessConnection
