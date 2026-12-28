/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinCumulativeLatitude
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinHarmonicStrip
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic

/-! Build finite harmonic comparison latitudes with uniform positive
derivative, and quantify the one-sided multiplicative density error.
There is no assumption of solvability of a smooth strip Dirichlet problem. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison

variable (S:Space)

def latWeight (x y:ℝ):ℝ:=S.v₀ (x,y)*exp (S.a (x,y))
theorem latWeight_cont (x:ℝ):Continuous (latWeight S x):=
  ((S.v₀_smooth.mul S.a_smooth.exp).comp (contDiff_const.prodMk contDiff_id)).continuous
theorem latWeight_pos (x y:ℝ):0<latWeight S x y:=mul_pos (vProfile_pos S _) (exp_pos _)
theorem latWeight_density (x y:ℝ):Latitude.density (latWeight S x) y=areaDensity S x y:=by
  unfold Latitude.density latWeight areaDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  ring
theorem areaSlice_eq_latMass (x:ℝ):areaSlice S x=2*π*Latitude.mass (latWeight S x):=by
  unfold areaSlice Latitude.mass
  simp_rw [latWeight_density]

structure ApproxData (δ:ℝ) where
  N : ℕ
  M : ℕ
  c : ℕ→ℝ
  d : ℕ→ℝ
  uniform:ℝ
  uniform_pos:0<uniform
  boundary_zero:∀ y∈Icc 0 π,
    (1-δ)*Latitude.rate (latWeight S 0) y≤normalizedCosPoly N c y
  boundary_pi:∀ y∈Icc 0 π,
    (1-δ)*Latitude.rate (latWeight S π) y≤normalizedCosPoly M d y
  lower:∀p∈closedOrbitRect2,uniform≤stripDerivative S.μ N M c d p

theorem exists_approxData {δ:ℝ}(hd:0<δ)(hd1:δ<1):Nonempty (ApproxData S δ):=by
  let L:=latWeight S 0
  let R:=latWeight S π
  have hL:Continuous L:=latWeight_cont S 0
  have hR:Continuous R:=latWeight_cont S π
  have Lp:∀y∈Icc 0 π,0<L y:=fun y _=>latWeight_pos S 0 y
  have Rp:∀y∈Icc 0 π,0<R y:=fun y _=>latWeight_pos S π y
  obtain ⟨a,ha,ma⟩:=isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) π).Nonempty from ⟨0,⟨le_rfl,pi_pos.le⟩⟩) (Latitude.rate_contOn L hL Lp)
  obtain ⟨b,hb,mb⟩:=isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) π).Nonempty from ⟨0,⟨le_rfl,pi_pos.le⟩⟩) (Latitude.rate_contOn R hR Rp)
  let m:=min (Latitude.rate L a) (Latitude.rate R b)
  have mp:0<m:=lt_min (Latitude.rate_pos L hL Lp ha) (Latitude.rate_pos R hR Rp hb)
  have lm(y:ℝ)(hy:y∈Icc 0 π):m≤Latitude.rate L y:=
    (min_le_left _ _).trans (ma hy)
  have rm(y:ℝ)(hy:y∈Icc 0 π):m≤Latitude.rate R y:=
    (min_le_right _ _).trans (mb hy)
  have tol:0<δ*m:=mul_pos hd mp
  obtain ⟨N,_hN,c,hc⟩:=normalized_cosine_approx (Latitude.rate_contOn L hL Lp)
    (Latitude.rate_integral_pi L hL Lp) tol
  obtain ⟨M,_hM,d,hd0⟩:=normalized_cosine_approx (Latitude.rate_contOn R hR Rp)
    (Latitude.rate_integral_pi R hR Rp) tol
  have bl(y:ℝ)(hy:y∈Icc 0 π):(1-δ)*Latitude.rate L y≤normalizedCosPoly N c y:=by
    have h:= (abs_lt.mp (hc y hy)).1
    have q:=mul_le_mul_of_nonneg_left (lm y hy) hd.le
    nlinarith
  have br(y:ℝ)(hy:y∈Icc 0 π):(1-δ)*Latitude.rate R y≤normalizedCosPoly M d y:=by
    have h:= (abs_lt.mp (hd0 y hy)).1
    have q:=mul_le_mul_of_nonneg_left (rm y hy) hd.le
    nlinarith
  refine ⟨⟨N,M,c,d,(1-δ)*m,mul_pos (sub_pos.mpr hd1) mp,bl,br,?_⟩⟩
  intro p hp
  apply derivative_lower_bound S.μ_pos N M c d ((1-δ)*m) _ p hp
  intro y hy
  exact ⟨(mul_le_mul_of_nonneg_left (lm y hy) (sub_nonneg.mpr hd1.le)).trans (bl y hy),
    (mul_le_mul_of_nonneg_left (rm y hy) (sub_nonneg.mpr hd1.le)).trans (br y hy)⟩

variable {δ:ℝ}(D:ApproxData S δ)

def ApproxData.v {S:Space} {δ:ℝ} (D:ApproxData S δ) : OrbitPlane→ℝ:=stripAngle S.μ D.N D.M D.c D.d
def ApproxData.vy {S:Space} {δ:ℝ} (D:ApproxData S δ) : OrbitPlane→ℝ:=stripDerivative S.μ D.N D.M D.c D.d

theorem approx_v_smooth:ContDiff ℝ ∞ D.v:=angle_smooth S.μ D.N D.M D.c D.d
theorem approx_vy_smooth:ContDiff ℝ ∞ D.vy:=stripDerivative_smooth S.μ D.N D.M D.c D.d
theorem approx_v_rate:orbD 1 D.v=D.vy:=funext (angle_derivative S.μ D.N D.M D.c D.d)
theorem approx_vy_pos {p:OrbitPlane}(hp:p∈closedOrbitRect2):0<D.vy p:=D.uniform_pos.trans_le (D.lower p hp)

theorem approx_v_ends (x:ℝ):D.v (x,0)=0∧D.v (x,π)=π:=angle_axes S.μ D.N D.M D.c D.d x
theorem approx_v_integral (x:ℝ){y:ℝ}(hy:y∈Icc 0 π):
    (∫ t in (0:ℝ)..y,D.vy (x,t))=D.v (x,y)∧
      (∫ t in y..π,D.vy (x,t))=π-D.v (x,y):=by
  have hs:Continuous (fun t=>D.vy (x,t)):=(approx_vy_smooth S D).continuous.comp
    (continuous_const.prodMk continuous_id)
  have vC:Continuous (fun t=>D.v (x,t)):=(approx_v_smooth S D).continuous.comp
    (continuous_const.prodMk continuous_id)
  have d(t:ℝ):HasDerivAt (fun t=>D.v (x,t)) (D.vy (x,t)) t:=by
    rw [←approx_v_rate S D]
    exact sliceY_hasDeriv (approx_v_smooth S D) x t
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 vC.continuousOn
      (fun t _=>d t) (hs.intervalIntegrable _ _),(approx_v_ends S D x).1,sub_zero]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2 vC.continuousOn
      (fun t _=>d t) (hs.intervalIntegrable _ _),(approx_v_ends S D x).2]

theorem approx_v_interior {p:OrbitPlane}(hx:p.1∈Icc 0 π)(hy:p.2∈Ioo 0 π):
    D.v p∈Ioo 0 π:=by
  let x:=p.1
  let y:=p.2
  have hs:Continuous (fun t=>D.vy (x,t)):=(approx_vy_smooth S D).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hy0:0<y:=hy.1
  have hyπ:y<π:=hy.2
  have L:0<∫ t in (0:ℝ)..y,D.vy (x,t):=by
    apply intervalIntegral.integral_pos hy0 hs.continuousOn
    · intro t ht
      exact (approx_vy_pos S D (p:=(x,t)) ⟨hx,⟨ht.1.le,ht.2.trans hyπ.le⟩⟩).le
    · refine ⟨y/2,⟨(half_pos hy0).le,(half_lt_self hy0).le⟩,?_⟩
      exact approx_vy_pos S D (p:=(x,y/2)) ⟨hx,⟨(half_pos hy0).le,(half_lt_self hy0).le.trans hyπ.le⟩⟩
  have R:0<∫ t in y..π,D.vy (x,t):=by
    apply intervalIntegral.integral_pos hyπ hs.continuousOn
    · intro t ht
      exact (approx_vy_pos S D (p:=(x,t)) ⟨hx,⟨hy0.le.trans ht.1.le,ht.2⟩⟩).le
    · refine ⟨(y+π)/2,⟨by linarith,by linarith⟩,?_⟩
      exact approx_vy_pos S D (p:=(x,(y+π)/2)) ⟨hx,⟨by change 0≤(y+π)/2;linarith [hy0,pi_pos],by change (y+π)/2≤π;linarith [hyπ]⟩⟩
  have E:=approx_v_integral S D x (Ioo_subset_Icc_self hy)
  rw [E.1] at L;rw [E.2] at R
  exact ⟨L,sub_pos.mp R⟩

theorem approx_boundary_rate {x:ℝ}(hx:x=0∨x=π)(y:ℝ)(hy:y∈Icc 0 π):
    (1-δ)*Latitude.rate (latWeight S x) y≤D.vy (x,y):=by
  have H:=derivative_horizons S.μ_pos D.N D.M D.c D.d y
  rcases hx with h|h
  · subst x
    change _≤stripDerivative S.μ D.N D.M D.c D.d (0,y)
    rw [H.1];exact D.boundary_zero y hy
  · subst x
    change _≤stripDerivative S.μ D.N D.M D.c D.d (π,y)
    rw [H.2];exact D.boundary_pi y hy

private theorem boundary_angle_mass {x:ℝ}(hx:x=0∨x=π){y:ℝ}(hy:y∈Icc 0 π):
    (1-δ)*Latitude.angle (latWeight S x) y≤D.v (x,y) ∧
    (1-δ)*(π-Latitude.angle (latWeight S x) y)≤π-D.v (x,y):=by
  let g:=latWeight S x
  have gc:=latWeight_cont S x
  have gp:∀ y∈Icc 0 π,0<g y:=fun y _=>latWeight_pos S x y
  have E:=Latitude.integral_rate g gc gp hy
  have F:=approx_v_integral S D x hy
  have vg:ContinuousOn (Latitude.rate g) (Icc 0 π):=Latitude.rate_contOn g gc gp
  have dc:Continuous (fun y=>D.vy (x,y)):=(approx_vy_smooth S D).continuous.comp
      (continuous_const.prodMk continuous_id)
  have h1:IntervalIntegrable (fun y=>(1-δ)*Latitude.rate g y) volume 0 y:=
    (continuousOn_const.mul (vg.mono (Icc_subset_Icc_right hy.2))).intervalIntegrable_of_Icc hy.1
  have h2:IntervalIntegrable (fun y=>(1-δ)*Latitude.rate g y) volume y π:=
    (continuousOn_const.mul (vg.mono (Icc_subset_Icc_left hy.1))).intervalIntegrable_of_Icc hy.2
  have b1:=intervalIntegral.integral_mono_on (μ:=volume) hy.1 h1 (dc.intervalIntegrable _ _)
    (fun t ht=>approx_boundary_rate S D hx t ⟨ht.1,ht.2.trans hy.2⟩)
  have b2:=intervalIntegral.integral_mono_on (μ:=volume) hy.2 h2 (dc.intervalIntegrable _ _)
    (fun t ht=>approx_boundary_rate S D hx t ⟨hy.1.trans ht.1,ht.2⟩)
  rw [intervalIntegral.integral_const_mul,E.1,F.1] at b1
  rw [intervalIntegral.integral_const_mul,E.2,F.2] at b2
  exact ⟨b1,b2⟩

private theorem sine_lower_of_barycentric {a b δ:ℝ}
    (ha:a∈Icc 0 π)(hδ:0<δ)(hδ1:δ<1)
    (h1:(1-δ)*a≤b)(h2:(1-δ)*(π-a)≤π-b):
    (1-δ)*sin a≤sin b:=by
  let c:ℝ:=(b-(1-δ)*a)/δ
  have c0:0≤c:=div_nonneg (sub_nonneg.mpr h1) hδ.le
  have cπ:c≤π:=(div_le_iff₀ hδ).2 (by nlinarith [h2])
  have hc:c∈Icc 0 π:=⟨c0,cπ⟩
  have e:b=(1-δ)*a+δ*c:=by unfold c;field_simp [hδ.ne'];ring
  have h:=strictConcaveOn_sin_Icc.concaveOn.2 ha hc (sub_nonneg.mpr hδ1.le) hδ.le
    (show (1-δ)+δ=1 by ring)
  change (1-δ)*sin a+δ*sin c≤sin ((1-δ)*a+δ*c) at h
  rw [←e] at h
  exact (le_add_of_nonneg_right (mul_nonneg hδ.le (sin_nonneg_of_nonneg_of_le_pi c0 cπ))).trans h

theorem approx_density_bound (hd:0<δ)(hd1:δ<1) {x:ℝ}(hx:x=0∨x=π)
    {y:ℝ}(hy:y∈Ioo 0 π):
    ((1-δ)^2)*(2*areaDensity S x y/Latitude.mass (latWeight S x))≤
      sin (D.v (x,y))*D.vy (x,y):=by
  let g:=latWeight S x
  have gc:=latWeight_cont S x
  have gp:∀ y∈Icc 0 π,0<g y:=fun y _=>latWeight_pos S x y
  have hA:=Latitude.angle_interior g gc gp hy
  have H:=boundary_angle_mass S D hx (Ioo_subset_Icc_self hy)
  have xmem:x∈Icc 0 π:=by rcases hx with h|h <;> simp [h,pi_pos.le]
  have lowS:=sine_lower_of_barycentric (Ioo_subset_Icc_self hA) hd hd1 H.1 H.2
  have lowD:=approx_boundary_rate S D hx y (Ioo_subset_Icc_self hy)
  have S0:0≤(1-δ)*sin (Latitude.angle g y):=
    mul_nonneg (sub_nonneg.mpr hd1.le) (sin_pos_of_pos_of_lt_pi hA.1 hA.2).le
  have D0:0≤(1-δ)*Latitude.rate g y:=mul_nonneg (sub_nonneg.mpr hd1.le)
    (Latitude.rate_pos g gc gp (Ioo_subset_Icc_self hy)).le
  have F:=mul_le_mul lowS lowD D0 (S0.trans lowS)
  have E:=Latitude.density_cancellation g gc gp hy
  rw [latWeight_density] at E
  calc
    _=(1-δ)^2*(sin (Latitude.angle g y)*Latitude.rate g y):=by rw [E]
    _=((1-δ)*sin (Latitude.angle g y))*((1-δ)*Latitude.rate g y):=by ring
    _≤_:=F

end TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison
