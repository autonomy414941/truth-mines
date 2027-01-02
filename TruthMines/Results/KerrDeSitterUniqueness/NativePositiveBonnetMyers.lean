/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveMinimizingIndex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Intrinsic positive Bonnet--Myers diameter and compactness

The actual normal parallel sine frame and the genuine nonnegative
second length variation give the Ricci trace estimate. The actual
Hopf--Rinow minimizer and total exponential then give every point in
the continuous image of a genuine compact closed tangent ball.
The complete metric here is the actual positive Riemannian metric. -/

@[expose] public noncomputable section
open Set Filter Metric Bundle MeasureTheory Manifold
open scoped Manifold Topology ContDiff Interval BigOperators ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

theorem bonnetMyers_sin_sq_integral {L:ℝ}(hL:0<L):
    (∫t in (0:ℝ)..L,Real.sin (Real.pi*t/L)^2)=L/2:=by
  have hk:Real.pi/L≠0:=div_ne_zero Real.pi_ne_zero hL.ne'
  have he:∀t:ℝ,Real.pi*t/L=(Real.pi/L)*t:=fun t=>by ring
  rw [intervalIntegral.integral_congr (fun t _=>congrArg (fun x:ℝ=>Real.sin x^2) (he t))]
  have H:=intervalIntegral.integral_comp_mul_left (f:=fun x:ℝ=>Real.sin x^2)
    (a:=0) (b:=L) hk
  change (∫t in (0:ℝ)..L,Real.sin (Real.pi/L*t)^2)=_
  rw [H,smul_eq_mul,mul_zero,div_mul_cancel₀ _ hL.ne',integral_sin_sq]
  simp [Real.sin_pi,Real.sin_zero]
  field_simp [Real.pi_ne_zero]

theorem bonnetMyers_cos_sq_integral {L:ℝ}(hL:0<L):
    (∫t in (0:ℝ)..L,Real.cos (Real.pi*t/L)^2)=L/2:=by
  have hk:Real.pi/L≠0:=div_ne_zero Real.pi_ne_zero hL.ne'
  have he:∀t:ℝ,Real.pi*t/L=(Real.pi/L)*t:=fun t=>by ring
  rw [intervalIntegral.integral_congr (fun t _=>congrArg (fun x:ℝ=>Real.cos x^2) (he t))]
  have H:=intervalIntegral.integral_comp_mul_left (f:=fun x:ℝ=>Real.cos x^2)
    (a:=0) (b:=L) hk
  change (∫t in (0:ℝ)..L,Real.cos (Real.pi/L*t)^2)=_
  rw [H,smul_eq_mul,mul_zero,div_mul_cancel₀ _ hL.ne',integral_cos_sq]
  simp [Real.sin_pi,Real.sin_zero]
  field_simp [Real.pi_ne_zero]

variable {E M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T3Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E×E)
local notation "TM" => TangentBundle I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M→Type _)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-- Bonnet--Myers bound on the actual length of a genuine minimizing
unit-speed geodesic. The Ricci convention is the native R(w,T)T trace,
with lower bound κ g, not an unspecified sectional curvature bound. -/
theorem positive_minimizing_geodesic_bonnetMyers_length
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)(htor:D.torsion=0)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos; CompleteSpace M)
    (hn:2≤Module.finrank ℝ E){κ:ℝ}(hκ:0<κ)
    (hRic:∀p:M,∀v:TangentSpace I₀ p,κ*g.form p v v≤
      CurvatureOperator.ricciTensor D hreg htor p v v)
    {γ:ℝ→M}(hg:IsGeodesicOn D γ univ)
    (hunit:∀t,g.form (γ t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)=1)
    {L:ℝ}(hL:0<L)
    (hmin:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos;
      edist (γ 0) (γ L)=ENNReal.ofReal L):
    L≤Real.pi*Real.sqrt (((Module.finrank ℝ E:ℝ)-1)/κ):=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  have hn0:0<Module.finrank ℝ E:=by omega
  let i₀:Fin (Module.finrank ℝ E):=⟨0,hn0⟩
  let S:Finset (Fin (Module.finrank ℝ E)):=Finset.univ.erase i₀
  obtain ⟨b,hb,hpar,hV⟩:=positiveGeodesic_parallel_normal_sineFrame g hpos D hm hreg hg hunit hn0 hL
  let T:=curveVelocity (I:=I₀) γ
  let V:=fun i t=>Real.sin (Real.pi*t/L)•b t i
  let f:=fun i=>positiveIndexDensity g D hreg htor γ (V i)
  have nzero(i:Fin (Module.finrank ℝ E))(hi:i∈S):i≠i₀:=(Finset.mem_erase.mp hi).1
  have data(i:Fin (Module.finrank ℝ E))(hi:i∈S):
      Jacobi.SmoothOn γ (V i) univ∧V i 0=0∧V i L=0∧
      ∀t:ℝ,g.form (γ t) (V i t) (T t)=0∧
        Jacobi.alongRate D γ (V i) t=(Real.pi/L*Real.cos (Real.pi*t/L))•b t i∧
        g.form (γ t) (Jacobi.alongRate D γ (V i) t) (Jacobi.alongRate D γ (V i) t)=
          (Real.pi/L*Real.cos (Real.pi*t/L))^2:=
    hV i (nzero i hi)
  have nonneg(i:Fin (Module.finrank ℝ E))(hi:i∈S):0≤∫t in (0:ℝ)..L,f i t:=
    (positiveGeodesic_minimizing_index_nonneg g hpos D hm htor hreg hcomplete γ (V i)
      hg (data i hi).1 hunit (fun t=>((data i hi).2.2.2 t).1) hL
      (data i hi).2.1 (data i hi).2.2.1 hmin).2.2
  have int(i:Fin (Module.finrank ℝ E))(hi:i∈S):IntervalIntegrable (f i) volume 0 L:=
    (positiveIndexDensity_continuous g hpos D hm htor hreg hcomplete γ (V i)
      hg (data i hi).1 hunit (fun t=>((data i hi).2.2.2 t).1)).intervalIntegrable _ _
  let sec:=fun i t=>g.form (γ t) (CurvatureOperator.curvatureTensor D hreg htor
    (γ t) (b t i) (T t) (T t)) (b t i)
  have fp(i:Fin (Module.finrank ℝ E))(hi:i∈S)(t:ℝ):
      f i t=(Real.pi/L*Real.cos (Real.pi*t/L))^2-Real.sin (Real.pi*t/L)^2*sec i t:=by
    unfold f positiveIndexDensity
    rw [((data i hi).2.2.2 t).2.2]
    simp only [V,sec,T,map_smul,smul_apply,smul_eq_mul]
    ring
  have scard:(S.card:ℝ)=(Module.finrank ℝ E:ℝ)-1:=by
    dsimp [S]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀),Finset.card_univ,Fintype.card_fin,
      Nat.cast_sub (by omega : 1≤Module.finrank ℝ E)]
    norm_num
  have sumsec(t:ℝ):∑i∈S,sec i t=CurvatureOperator.ricciTensor D hreg htor (γ t) (T t) (T t):=
    (positiveRicci_normal_trace g hpos D hm hreg htor (γ t) (b t) (T t) i₀ (hb t)).symm
  let n:ℝ:=(Module.finrank ℝ E:ℝ)-1
  let G:=fun t:ℝ=>n*(Real.pi/L)^2*Real.cos (Real.pi*t/L)^2-κ*Real.sin (Real.pi*t/L)^2
  have pt(t:ℝ):(∑i∈S,f i t)≤G t:=by
    have sum_eq:(∑i∈S,f i t)=n*(Real.pi/L*Real.cos (Real.pi*t/L))^2-
        Real.sin (Real.pi*t/L)^2*(CurvatureOperator.ricciTensor D hreg htor (γ t) (T t) (T t)):=by
      rw [Finset.sum_congr rfl (fun i hi=>fp i hi t),Finset.sum_sub_distrib,
        Finset.sum_const,nsmul_eq_mul,scard,←Finset.mul_sum,sumsec]
    rw [sum_eq]
    have H:=hRic (γ t) (T t)
    change κ*g.form (γ t) (T t) (T t)≤_ at H
    rw [show g.form (γ t) (T t) (T t)=1 from hunit t,mul_one] at H
    dsimp [G]
    rw [mul_pow,←mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (Real.sin (Real.pi*t/L)))]
  have sum0:0≤∫t in (0:ℝ)..L,∑i∈S,f i t:=by
    rw [intervalIntegral.integral_finsetSum int]
    exact Finset.sum_nonneg nonneg
  have sumint:IntervalIntegrable (fun t=>∑i∈S,f i t) volume 0 L:=
    by
      have eq:(∑ i∈S,f i)=(fun t=>∑i∈S,f i t):=by
        funext t
        exact Finset.sum_apply t S f
      rw [←eq]
      exact IntervalIntegrable.sum (s:=S) int
  have hcos:Continuous (fun t:ℝ=>Real.cos (Real.pi*t/L)^2):=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)).pow 2
  have hsin:Continuous (fun t:ℝ=>Real.sin (Real.pi*t/L)^2):=
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L)).pow 2
  have Gint:IntervalIntegrable G volume 0 L:=
    ((continuous_const.mul hcos).sub (continuous_const.mul hsin)).intervalIntegrable _ _
  have g0:0≤∫t in (0:ℝ)..L,G t:=sum0.trans (intervalIntegral.integral_mono_on hL.le sumint Gint (fun t _=>pt t))
  have gValue:(∫t in (0:ℝ)..L,G t)=n*(Real.pi/L)^2*(L/2)-κ*(L/2):=by
    unfold G
    rw [intervalIntegral.integral_sub ((hcos.const_mul _).intervalIntegrable _ _)
      ((hsin.const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,bonnetMyers_cos_sq_integral hL,bonnetMyers_sin_sq_integral hL]
  rw [gValue] at g0
  have hineq:κ*L^2≤n*Real.pi^2:=by
    have he:n*(Real.pi/L)^2*(L/2)-κ*(L/2)=(n*Real.pi^2-κ*L^2)/(2*L):=by
      field_simp [hL.ne']
    rw [he] at g0
    have hh:=mul_nonneg g0 (show 0≤2*L by positivity)
    rw [div_mul_cancel₀ _ (by positivity : 2*L≠0)] at hh
    exact sub_nonneg.mp hh
  have hn':0≤n:=by dsimp [n];exact sub_nonneg.mpr (by exact_mod_cast (show 1≤Module.finrank ℝ E by omega))
  have H: L^2≤(Real.pi*Real.sqrt (n/κ))^2:=by
    rw [mul_pow,Real.sq_sqrt (div_nonneg hn' hκ.le)]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hκ).mpr
    linarith only [hineq,show L^2*κ=κ*L^2 by ring,show Real.pi^2*n=n*Real.pi^2 by ring]
  change L≤Real.pi*Real.sqrt (n/κ)
  have hright:0≤Real.pi*Real.sqrt (n/κ):=mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)
  nlinarith only [H,hL.le,hright]

variable [ConnectedSpace M]

/-- The genuine intrinsic Riemannian distance satisfies the
Bonnet--Myers bound on a connected complete positive manifold. -/
theorem positive_bonnetMyers_distance
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)(htor:D.torsion=0)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos; CompleteSpace M)
    (hn:2≤Module.finrank ℝ E){κ:ℝ}(hκ:0<κ)
    (hRic:∀p:M,∀v:TangentSpace I₀ p,κ*g.form p v v≤
      CurvatureOperator.ricciTensor D hreg htor p v v)
    (x y:M):
    positiveRiemannianDistance g hpos x y≤Real.pi*Real.sqrt (((Module.finrank ℝ E:ℝ)-1)/κ):=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  let _:EMetricSpace M:=positiveRiemannianEMetric g hpos
  let L:=positiveRiemannianDistance g hpos x y
  have hn':0≤(Module.finrank ℝ E:ℝ)-1:=sub_nonneg.mpr (by exact_mod_cast (show 1≤Module.finrank ℝ E by omega))
  have hL:0≤L:=positiveRiemannianDistance_nonneg g hpos x y
  by_cases hL0:L=0
  · change L≤_
    rw [hL0]
    exact mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)
  have hLp:0<L:=lt_of_le_of_ne hL (Ne.symm hL0)
  obtain ⟨γ,hg,h0,hEnd,hLen,hunit⟩:=positive_metric_complete_minimizing_geodesic g hpos D hm htor hreg hcomplete x y
  have he:edist (γ 0) (γ L)=ENNReal.ofReal L:=by
    rw [h0,hEnd]
    exact (positiveRiemannianDistance_ofReal g hpos x y).symm
  exact positive_minimizing_geodesic_bonnetMyers_length g hpos D hm htor hreg hcomplete hn hκ hRic hg (hunit hLp) hLp he

/-- The same diameter estimate literally for the native extended
Riemannian metric. -/
theorem positive_bonnetMyers_edist
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)(htor:D.torsion=0)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos; CompleteSpace M)
    (hn:2≤Module.finrank ℝ E){κ:ℝ}(hκ:0<κ)
    (hRic:∀p:M,∀v:TangentSpace I₀ p,κ*g.form p v v≤
      CurvatureOperator.ricciTensor D hreg htor p v v)(x y:M):
    letI:EMetricSpace M:=positiveRiemannianEMetric g hpos
    edist x y≤ENNReal.ofReal (Real.pi*Real.sqrt (((Module.finrank ℝ E:ℝ)-1)/κ)):=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  let _:EMetricSpace M:=positiveRiemannianEMetric g hpos
  change riemannianEDist I₀ x y≤_
  rw [←positiveRiemannianDistance_ofReal g hpos x y]
  exact ENNReal.ofReal_le_ofReal (positive_bonnetMyers_distance g hpos D hm htor hreg hcomplete hn hκ hRic x y)

omit [CompleteSpace E] [T3Space M] [ConnectedSpace M] in
/-- Every genuine fixed closed positive-form ball in the tangent model
is compact, by coercivity and finite dimensionality. -/
theorem positiveFormRadius_isCompact_closedBall_of_nonneg
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (x:M){R:ℝ}(hR:0≤R):
    IsCompact {v:E|positiveFormRadius (E:=E) (g.form x:E→L[ℝ]E→L[ℝ]ℝ) v≤R}:=by
  obtain ⟨c,hc,hco⟩:=positive_form_coercive (E:=E) (g.form x:E→L[ℝ]E→L[ℝ]ℝ) (hpos x)
  let r:=Real.sqrt (R^2/c)
  apply (isCompact_closedBall (0:E) r).of_isClosed_subset
    (isClosed_Iic.preimage (positiveFormRadius_continuous (E:=E) (g.form x:E→L[ℝ]E→L[ℝ]ℝ)))
  intro v hv
  have hV:0≤g.form x v v:=by
    by_cases hz:v=0
    · simp [hz]
    · exact (hpos x v hz).le
  have H:Real.sqrt (g.form x v v)≤R:=hv
  have hs:=pow_le_pow_left₀ (Real.sqrt_nonneg _) H 2
  rw [Real.sq_sqrt hV] at hs
  have hv2:‖v‖^2≤R^2/c:=(le_div_iff₀ hc).mpr (calc
    ‖v‖^2*c=c*‖v‖^2:=mul_comm _ _
    _≤g.form x v v:=hco v
    _≤R^2:=hs)
  have hr2:r^2=R^2/c:=Real.sq_sqrt (div_nonneg (pow_nonneg hR 2) hc.le)
  rw [mem_closedBall,dist_zero_right]
  nlinarith [norm_nonneg v,show 0≤r from Real.sqrt_nonneg _]

/-- The total native exponential maps the actual closed tangent ball
of any intrinsic diameter bound onto the entire manifold. -/
theorem positive_metric_diameter_exponential_image
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)(htor:D.torsion=0)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos; CompleteSpace M)
    {R:ℝ}(hR:0≤R)(hdiam:∀x y:M,positiveRiemannianDistance g hpos x y≤R)(x:M):
    (fun v:E=>exponential D hreg (TotalSpace.mk' E x v)) ''
        {v:E|positiveFormRadius (E:=E) (g.form x:E→L[ℝ]E→L[ℝ]ℝ) v≤R}=univ:=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  apply eq_univ_of_forall
  intro y
  let L:=positiveRiemannianDistance g hpos x y
  have hL:0≤L:=positiveRiemannianDistance_nonneg g hpos x y
  by_cases h0:L=0
  · have he:x=y:=(positiveRiemannianDistance_zero_iff g hpos x y).mp h0
    exact ⟨0,by simpa only [mem_ofPred_eq,positiveFormRadius_zero] using hR,
      (exponential_zero_and_derivative D hreg x).1.trans he⟩
  have hLp:0<L:=lt_of_le_of_ne hL (Ne.symm h0)
  obtain ⟨γ,hg,hγ0,hγL,_,hunit⟩:=positive_metric_complete_minimizing_geodesic g hpos D hm htor hreg hcomplete x y
  let u:TM:=tangentLift (E:=E) γ 0
  let v:E:=L•curveVelocity (I:=I₀) γ 0
  have hu:=maximalGeodesic_maximal D hreg u isOpen_univ (show (univ:Set ℝ).OrdConnected from inferInstance)
    (mem_univ 0) hg rfl
  have hEnd:=hu.2 (mem_univ L)
  have hExp:=exponential_radial D hreg u (hu.1 (mem_univ L))
  have he:scaleVector L u=TotalSpace.mk' E x v:=TotalSpace.ext hγ0 (by rfl)
  have hp:g.form x v v=L^2:=by
    have H:g.form (γ 0) v v=L^2:=by
      dsimp [v]
      simp only [map_smul,smul_apply,smul_eq_mul,hunit hLp 0]
      ring
    exact (congrArg (fun p:M=>g.form p v v) hγ0).symm.trans H
  refine ⟨v,?_,?_⟩
  · change Real.sqrt (g.form x v v)≤R
    rw [hp,Real.sqrt_sq hL]
    exact hdiam x y
  · change exponential D hreg (TotalSpace.mk' E x v)=y
    rw [←he,hExp.2,hEnd]
    exact hγL

/-- The positive complete connected manifold is compact under the
genuine Ricci lower bound, in its original manifold topology. -/
theorem positive_bonnetMyers_compact
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)(htor:D.torsion=0)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos; CompleteSpace M)
    (hn:2≤Module.finrank ℝ E){κ:ℝ}(hκ:0<κ)
    (hRic:∀p:M,∀v:TangentSpace I₀ p,κ*g.form p v v≤
      CurvatureOperator.ricciTensor D hreg htor p v v):
    CompactSpace M:=by
  let x:M:=Classical.choice (inferInstance:Nonempty M)
  let R:=Real.pi*Real.sqrt (((Module.finrank ℝ E:ℝ)-1)/κ)
  have hR:0≤R:=mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)
  have hc:=positiveFormRadius_isCompact_closedBall_of_nonneg g hpos x hR
  have hdom:=positive_metric_complete_exponentialDomain_univ g hpos D hm hreg hcomplete
  have hExp:=exponential_smooth D hreg
  rw [hdom,contMDiffOn_univ] at hExp
  have hp:Continuous (fun v:E=>(TotalSpace.mk' E x (v:TangentSpace I₀ x):TM)):=
    FiberBundle.continuous_totalSpaceMk E (TangentSpace I₀) x
  have e:=positive_metric_diameter_exponential_image g hpos D hm htor hreg hcomplete hR
    (positive_bonnetMyers_distance g hpos D hm htor hreg hcomplete hn hκ hRic) x
  have H:=hc.image (hExp.continuous.comp hp)
  exact ⟨e ▸ H⟩

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
