module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeDensityGap
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeAllJEstimates
import Mathlib.Tactic

/-! # The all-rotation a priori estimates imply a nonperturbative
slow-rotation curvature cone. The bound is relative to the genuine
cosmological chiral weight rather than a pointwise constant-Weyl
hypothesis. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner Optical
local notation "Plane" => (ℝ×ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem rod_density_zero {F:Fields}{u v:Plane→ℝ}
    (U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(V:∀q:Plane,F.axial q=Real.sin q.2*v q):
    ∀z∈Dπ,z∉Ωπ → orbitRadius F z=0:=by
  intro z hz bad
  unfold orbitRadius
  rcases eq_or_lt_of_le hz.1.1 with h|h
  · rw [U,←h,Real.sin_zero,zero_mul,zero_mul]
  · rcases lt_or_eq_of_le hz.1.2 with t|t
    · rcases eq_or_lt_of_le hz.2.1 with b|b
      · rw [V,←b,Real.sin_zero,zero_mul,mul_zero]
      · rcases lt_or_eq_of_le hz.2.2 with c|c
        · exact False.elim (bad ⟨⟨h,t⟩,⟨b,c⟩⟩)
        · rw [V,c,Real.sin_pi,zero_mul,mul_zero]
    · rw [U,t,Real.sin_pi,zero_mul,zero_mul]

theorem native_slow_rotation_cone {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift u v a:Plane→ℝ}
    {μ Λ J:ℝ}(hm:0<μ)(Λ0:0<Λ)
    (S:F.Solves μ Λ Ωπ)(shiftEq:F.IsShift μ shift Ωπ)
    (every:∀q∈Ωπ,∃p:X,proj (c p)=q∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ωπ Λ))
    (us:ContDiff ℝ ∞ u)(vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)
    (ys:ContDiff ℝ ∞ F.twist)(ss:ContDiff ℝ ∞ shift)
    (U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(V:∀q:Plane,F.axial q=Real.sin q.2*v q)(A:F.conformal=a)
    (uvp:∀q∈Dπ,0<u q∧0<v q)
    (ur:∀x y,u (-x,y)=u (x,y)∧u (2*Real.pi-x,y)=u (x,y)∧u (x,-y)=u (x,y)∧u (x,2*Real.pi-y)=u (x,y))
    (vr:∀x y,v (-x,y)=v (x,y)∧v (2*Real.pi-x,y)=v (x,y)∧v (x,-y)=v (x,y)∧v (x,2*Real.pi-y)=v (x,y))
    (ar:∀x y,a (-x,y)=a (x,y)∧a (2*Real.pi-x,y)=a (x,y)∧a (x,-y)=a (x,y)∧a (x,2*Real.pi-y)=a (x,y))
    (yr:∀x y,F.twist (-x,y)=F.twist (x,y)∧F.twist (2*Real.pi-x,y)=F.twist (x,y))
    (sr:∀x y,shift (-x,y)=shift (x,y)∧shift (2*Real.pi-x,y)=shift (x,y))
    (strut0:∀x∈Ioo 0 Real.pi,v (x,0)=Real.exp (a (x,0)))
    (strutπ:∀x∈Ioo 0 Real.pi,v (x,Real.pi)=Real.exp (a (x,Real.pi)))
    (Yaxis:∀x∈Icc 0 Real.pi,F.twist (x,0)= -4*J∧F.twist (x,Real.pi)=4*J)
    (slow:let Ab:=2*Real.pi*(∫y in (0:ℝ)..Real.pi,completionDensity F (0,y))
          let Ac:=2*Real.pi*(∫y in (0:ℝ)..Real.pi,completionDensity F (Real.pi,y))
          |J|≤(10:ℝ)^(-23:ℤ)*Λ^3*(min Ab Ac)^4):
    ∃C:ℝ,∀z∈Ωπ,
      let n:=Λ/3+(1/4:ℝ)*gradSq μ F.conformal (orbitSigma F C) z
      0≤orbitSigma F C z∧0<n∧
      Λ*orbitSigma F C z/(3*n)≤8.34∧
      orbitSpinSq μ F z/4≤(121/400:ℝ)*n∧
      -(127/100:ℝ)*n≤orbitRealWeyl μ Λ F z:=by
  have H:=native_all_J_apriori hm Λ0 S shiftEq every us vs as ys ss U V A uvp ur vr ar yr sr strut0 strutπ Yaxis
  obtain ⟨Ab0,Ac0,_,bounds⟩:=H
  have rotateSmall:=slow_rotation_rescaled_twist Λ0 Ab0 Ac0 slow
  let M:=Λ/100
  have M0:0<M:=by unfold M;positivity
  have spin(z:Plane)(hz:z∈Ωπ):orbitSpinSq μ F z≤4*M:=by
    have K:=(bounds z hz).2.2.2.2.trans rotateSmall
    rw [←orbitSpinSq_eq_div] at K
    have J0:0≤orbitSpinSq μ F z:=by
      rw [orbitTwistVector_sq (S.positive _ hz).2]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have Q:= (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).2 K
    rw [Real.sq_sqrt J0,mul_pow,Real.sq_sqrt Λ0.le] at Q
    unfold M;linarith only [Q,Λ0]
  have Uf:ContDiff ℝ ∞ F.lapse:=by rw [funext U];exact (Real.contDiff_sin.comp contDiff_fst).mul us
  have Vf:ContDiff ℝ ∞ F.axial:=by rw [funext V];exact (Real.contDiff_sin.comp contDiff_snd).mul vs
  have Af:ContDiff ℝ ∞ F.conformal:=by rw [A];exact as
  have even:∀x y,F.conformal (-x,y)=F.conformal (x,y)∧F.conformal (2*Real.pi-x,y)=F.conformal (x,y)∧
    F.conformal (x,-y)=F.conformal (x,y)∧F.conformal (x,2*Real.pi-y)=F.conformal (x,y):=by rw [A];exact ar
  have rz:=rod_density_zero U V
  obtain ⟨p0,pO,C,σ0,σnon⟩:=normalized_density_point S Uf.continuous Vf.continuous rz
  have floor:=native_negative_weyl_floor hm Λ0 M0 (le_rfl : M≤Λ/100) S shiftEq every Uf Vf Af ys rz σnon spin
  refine ⟨C,?_⟩
  intro z hz
  let G:=gradSq μ F.conformal (orbitSigma F C) z
  let n:=Λ/3+(1/4:ℝ)*G
  have G0:0≤G:=by unfold G;rw [orthoNorm_eq];exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have n0:0<n:=by unfold n;positivity
  have gap:=native_density_gap hm Λ0 M0 (le_rfl : M≤Λ/100) S shiftEq every Uf Vf Af even spin floor pO σ0 σnon hz
  have θ:M/Λ=(1/100:ℝ):=by unfold M;field_simp [Λ0.ne']
  have N8:gapN (M/Λ)≤8.34:=(gap_constants (div_nonneg M0.le Λ0.le) (le_of_eq θ)).2.2.2.1
  have HN:Λ*orbitSigma F C z/(3*n)≤gapN (M/Λ):=by
    convert gap using 1
    unfold n G;ring
  have spinB:orbitSpinSq μ F z/4≤(121/400:ℝ)*n:=by
    have q:=spin z hz
    unfold n M at *
    nlinarith only [q,G0,Λ0]
  have sigmaB:Λ*orbitSigma F C z≤8.34*(3*n):=(div_le_iff₀ (by positivity:0<3*n)).1 (HN.trans N8)
  have B:=floor z hz
  change 0≤orbitSigma F C z∧0<n∧_∧_∧_
  refine ⟨σnon z hz,n0,HN.trans N8,spinB,?_⟩
  unfold M at B
  dsimp only [n,G] at sigmaB G0 ⊢
  nlinarith only [B,sigmaB,G0,Λ0]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
