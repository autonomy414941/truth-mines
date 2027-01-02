module

public import TruthMines.Results.KerrDeSitterUniqueness.ConeCoordinates
public import TruthMines.Results.KerrDeSitterUniqueness.EinsteinFrameDefectBridge
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeSlowRotationCone
import Mathlib.Tactic

/-! # D4: unconditional curvature rigidity in the quantitative small-spin regime

The area comparison is made on the actual four-dimensional metric
of the frozen statement. The two signs of the twist are accounted
for in the compatibility of the inverse shift equations. The
curvature cone is then passed to the exact Dirichlet identity for
the actual Coulomb connection, including its variable boost.
Neither a constant boost nor a curvature bound is assumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness

theorem slow_rotation_petrovTypeD (S:Space)(P:ReducedConformalRouthianPackage S)
    (hJ:|P.J|≤slowRotationThresholdJ0 S.Λ S.horizonAreaLeft S.horizonAreaRight):
    SatisfiesPetrovTypeDOnExterior S P.Y P.lam:=by
  obtain ⟨T⟩:=globalTwist_exists S
  let F:=comparisonFields S T
  obtain ⟨D,every⟩:=NativeCircular.native_comparison_points S
  have sameJ:P.J=T.J:=by
    let x:=Real.pi/2
    have hx:x∈Ioo (0:ℝ) Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
    exact (P.komar_const x hx).symm.trans (T.komar x hx)
  have slow:let Ab:=2*Real.pi*(∫y in (0:ℝ)..Real.pi,completionDensity F (0,y))
            let Ac:=2*Real.pi*(∫y in (0:ℝ)..Real.pi,completionDensity F (Real.pi,y))
            |-T.J|≤(10:ℝ)^(-23:ℤ)*S.Λ^3*(min Ab Ac)^4:=by
    change |-T.J|≤(10:ℝ)^(-23:ℤ)*S.Λ^3*(min S.horizonAreaLeft S.horizonAreaRight)^4
    rw [abs_neg,←sameJ]
    unfold slowRotationThresholdJ0 at hJ
    have he:(10:ℝ)^(-23:ℤ)=((10:ℝ)^23)⁻¹:=by norm_num
    rw [he]
    exact hJ
  obtain ⟨C,cone⟩:=native_slow_rotation_cone S.μ_pos S.Λ_pos
    (comparisonFields_solve S T) (comparisonFields_shift S T) every
    S.u₀_smooth S.v₀_smooth S.a_smooth T.smooth.neg S.drag_smooth
    (fun _=>rfl) (fun _=>rfl) rfl S.quotient_pos
    S.u₀_reflected S.v₀_reflected S.a_reflected
    (comparisonFields_twist_reflected S T)
    (fun x y=>⟨(S.drag_reflected x y).1,(S.drag_reflected x y).2.1⟩)
    (fun x hx=>(S.strut_free_axes x (Ioo_subset_Icc_self hx)).1)
    (fun x hx=>(S.strut_free_axes x (Ioo_subset_Icc_self hx)).2)
    (fun x _=>comparisonFields_axis S T x) slow
  have H:∀p∈Exterior,
        -(127 / 100) * wirtingerCosmoWeightSq S.μ S.Λ S.U S.V S.a p ≤
          Real.exp (2 * S.a p) * (wirtingerSelfDualWeyl S.μ S.Λ S.U S.V S.a P.Y p).re ∧
        Complex.normSq (wirtingerTwist S.μ S.V P.Y p) ≤
          (121 / 400) * wirtingerCosmoWeightSq S.μ S.Λ S.U S.V S.a p:=by
    intro p hp
    let n:=S.Λ/3+(1/4:ℝ)*gradSq S.μ S.a (orbitSigma F C) p
    obtain ⟨_,_,_,hs,hE⟩:=cone p hp
    change orbitSpinSq S.μ F p/4≤(121/400:ℝ)*n at hs
    change -(127/100:ℝ)*n≤orbitRealWeyl S.μ S.Λ F p at hE
    rw [weight_eq_native S T C p hp,realWeyl_eq_native S T P p hp,spin_eq_native S T P p hp]
    change -(127/100:ℝ)*(Real.exp (2*S.a p)*n)≤
      Real.exp (2*S.a p)*orbitRealWeyl S.μ S.Λ F p ∧
      Real.exp (2*S.a p)*(orbitSpinSq S.μ F p/4)≤(121/400:ℝ)*(Real.exp (2*S.a p)*n)
    constructor
    · calc _=Real.exp (2*S.a p)*(-(127/100:ℝ)*n):=by ring
        _≤_:=mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
    · calc _≤Real.exp (2*S.a p)*((121/400:ℝ)*n):=
            mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
        _=_:=by ring
  intro p hp
  obtain ⟨a,b,c,d,e,f,g,_⟩:=smoothTwoHorizon_reE_or_negativeBarrier_petrovTypeD
    P.smooth_conformal (Or.inr H) p hp
  exact ⟨a,b,c,d,e,f,g⟩

end TruthMines.Results.KerrDeSitterUniqueness
