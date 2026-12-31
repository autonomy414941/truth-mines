module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.GlobalEnergyDistanceBound
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeSmoothMeridian
import Mathlib.Tactic

/-! # Native reflected axial profiles give the global energy estimate.
Regularity and absence of the boundary normal derivative are consequences
of the genuine even metric and twist profiles, not extra energy assumptions. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner Optical Prolate
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))
local notation "Bπ" => (Set.prod (univ:Set ℝ) (Ioo (0:ℝ) Real.pi))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

def horizontalReflect (b:ℝ)(q:Plane):Plane:=(b-q.1,q.2)
def horizontalReflectLinear:Plane→L[ℝ] Plane:=
  (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem horizontal_reflect_directional (b:ℝ){f:Plane→ℝ}{q:Plane}
    (hf:DifferentiableAt ℝ f q)(even:∀z,f (horizontalReflect b z)=f z)(v:Plane):
    directional v f (horizontalReflect b q)=directional (horizontalReflectLinear v) f q:=by
  have invol:horizontalReflect b (horizontalReflect b q)=q:=by ext <;> simp [horizontalReflect]
  have R(p:Plane):HasFDerivAt (horizontalReflect b) horizontalReflectLinear p:=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_sub b).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have F:HasFDerivAt f (fderiv ℝ f q) (horizontalReflect b (horizontalReflect b q)):=by
    rw [invol];exact hf.hasFDerivAt
  have H:=F.comp (horizontalReflect b q) (R (horizontalReflect b q))
  have E:f∘horizontalReflect b=f:=funext even
  rw [E] at H
  unfold directional
  rw [H.fderiv,ContinuousLinearMap.comp_apply]

theorem horizontal_reflect_gradient (μ b:ℝ){f:Plane→ℝ}{q:Plane}
    (hf:DifferentiableAt ℝ f q)(even:∀z,f (horizontalReflect b z)=f z):
    conformalDot μ f f (horizontalReflect b q)=conformalDot μ f f q:=by
  have x:=horizontal_reflect_directional b hf even (planarBasis 0)
  have y:=horizontal_reflect_directional b hf even (planarBasis 1)
  have X:horizontalReflectLinear (planarBasis 0)=-planarBasis 0:=by
    ext <;> simp [horizontalReflectLinear,planarBasis]
  have Y:horizontalReflectLinear (planarBasis 1)=planarBasis 1:=by
    ext <;> simp [horizontalReflectLinear,planarBasis]
  rw [X] at x;rw [Y] at y
  change orbitD 0 f (horizontalReflect b q)=directional (-planarBasis 0) f q at x
  change orbitD 1 f (horizontalReflect b q)=orbitD 1 f q at y
  have neg:directional (-planarBasis 0) f q= -orbitD 0 f q:=by unfold directional orbitD;rw [map_neg]
  rw [neg] at x
  rw [dot_forms,dot_forms]
  unfold dot d
  rw [x,y];ring

theorem native_global_energy_distance_bound {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift v a:Plane→ℝ}
    {μ Λ:ℝ}(hm:0<μ)(hΛ:0≤Λ)
    (S:F.Solves μ Λ Ωπ)(shiftEq:F.IsShift μ shift Ωπ)
    (every:∀z∈Ωπ,∃p:X,proj (c p)=z∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ωπ Λ))
    (vs:ContDiff ℝ ∞ v)(as:ContDiff ℝ ∞ a)(ys:ContDiff ℝ ∞ F.twist)
    (V:∀p:Plane,F.axial p=Real.sin p.2*v p)(A:F.conformal=a)
    (vp:∀p∈Dπ,0<v p)
    (vr:∀x y,v (-x,y)=v (x,y)∧v (2*Real.pi-x,y)=v (x,y)∧v (x,-y)=v (x,y)∧v (x,2*Real.pi-y)=v (x,y))
    (ar:∀x y,a (-x,y)=a (x,y)∧a (2*Real.pi-x,y)=a (x,y))
    (yr:∀x y,F.twist (-x,y)=F.twist (x,y)∧F.twist (2*Real.pi-x,y)=F.twist (x,y))
    {p:Plane}(hp:p∈Ωπ):
    (nearestRodDistance μ F p)^2*energy μ F p≤24 := by
  have v0:=reflected_profile_positive vp (fun x y=>(vr x y).1) (fun x y=>(vr x y).2.1)
    (fun x y=>(vr x y).2.2.1) (fun x y=>(vr x y).2.2.2)
  let H:=fun p:Plane=>v p*Real.exp (a p)
  have Hs:Continuous H:=vs.continuous.mul (Real.continuous_exp.comp as.continuous)
  have H0(q:Plane):0<H q:=mul_pos (v0 q) (Real.exp_pos _)
  have W(q:Plane):completionDensity F q=Real.sin q.2*H q:=by rw [completionDensity,V,A];unfold H;ring
  have WC:Continuous (completionDensity F):=by rw [funext W];exact (Real.continuous_sin.comp continuous_snd).mul Hs
  have D0:((0,0):Plane)∈Dπ:=⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩
  obtain ⟨p₀,hp₀,minp⟩:=(isCompact_Icc.prod isCompact_Icc : IsCompact Dπ).exists_isMinOn ⟨_,D0⟩ Hs.continuousOn
  let C:ℝ:=(H p₀)⁻¹
  have C0:0<C:=inv_pos.mpr (H0 _)
  have density(z:Plane)(hz:z∈Dπ):Real.sin z.2≤C*|completionDensity F z|:=by
    have sine:0≤Real.sin z.2:=Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1 hz.2.2
    rw [W,abs_of_nonneg (mul_nonneg sine (H0 _).le)]
    have X:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (minp hz) sine) C0.le
    have E:C*(Real.sin z.2*H p₀)=Real.sin z.2:=by dsimp [C];field_simp [(H0 _).ne']
    rwa [E] at X
  have Vs:ContDiff ℝ ∞ F.axial:=by rw [funext V];exact (Real.contDiff_sin.comp contDiff_snd).mul vs
  have pos(z:Plane)(hz:z.2∈Ioo 0 Real.pi):0<F.axial z:=by
    rw [V];exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2) (v0 _)
  have ks(z:Plane)(hz:z∈Bπ):ContDiffAt ℝ ∞ F.k z:=by
    unfold Routhian.VacuumFields.k Routhian.logArea
    rw [A]
    exact as.contDiffAt.add (Vs.contDiffAt.log (pos _ hz.2).ne')
  have kreg:ContDiffOn ℝ ∞ F.k Bπ:=fun z hz=>(ks z hz).contDiffWithinAt
  have logreg(z:Plane)(hz:z∈Bπ):ContDiffAt ℝ ∞ (Routhian.logAxial F.axial) z:=
    contDiffAt_const.mul (Vs.contDiffAt.log (pos _ hz.2).ne')
  have Ereg:ContDiffOn ℝ ∞ (energy μ F) Bπ:=by
    intro z hz
    have k:=ks z hz;have l:=logreg z hz
    have D1:ContDiffAt ℝ ∞ (conformalDot μ (Routhian.logAxial F.axial) (Routhian.logAxial F.axial)) z:=
      cd_dot μ (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using l)
        (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using l)
    have D2:ContDiffAt ℝ ∞ (conformalDot μ F.twist F.twist) z:=
      cd_dot μ (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using ys.contDiffAt)
        (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using ys.contDiffAt)
    have H:ContDiffAt ℝ ∞ (energy μ F) z:=by
      unfold energy areaScale
      exact (D1.add (((contDiffAt_const.mul l).neg.exp).mul D2)).div
        (contDiffAt_const.mul ((contDiffAt_const.mul k).exp)) (mul_ne_zero (by norm_num) (Real.exp_ne_zero _))
    exact H.contDiffWithinAt
  have parity(b:ℝ)(ve:∀z,v (horizontalReflect b z)=v z)
      (ae:∀z,a (horizontalReflect b z)=a z)(ye:∀z,F.twist (horizontalReflect b z)=F.twist z):
      (∀z,F.k (horizontalReflect b z)=F.k z)∧
      ∀z∈Bπ,energy μ F (horizontalReflect b z)=energy μ F z:=by
    have Ve(z:Plane):F.axial (horizontalReflect b z)=F.axial z:=by rw [V,V,ve];rfl
    have le(z:Plane):Routhian.logAxial F.axial (horizontalReflect b z)=Routhian.logAxial F.axial z:=by
      unfold Routhian.logAxial;rw [Ve]
    have K(z:Plane):F.k (horizontalReflect b z)=F.k z:=by unfold Routhian.VacuumFields.k Routhian.logArea;rw [A,ae,Ve]
    refine ⟨K,?_⟩
    intro z hz
    unfold energy areaScale
    rw [K,le,horizontal_reflect_gradient μ b ((logreg z hz).differentiableAt (by simp)) le,
      horizontal_reflect_gradient μ b (ys.differentiable (by simp) _) ye]
  obtain ⟨kl,el⟩:=parity 0 (fun z=>by simpa [horizontalReflect] using (vr z.1 z.2).1)
    (fun z=>by simpa [horizontalReflect] using (ar z.1 z.2).1)
    (fun z=>by simpa [horizontalReflect] using (yr z.1 z.2).1)
  obtain ⟨kr,er⟩:=parity (2*Real.pi) (fun z=>(vr z.1 z.2).2.1) (fun z=>(ar z.1 z.2).2)
    (fun z=>(yr z.1 z.2).2)
  exact global_energy_distance_bound hm hΛ C0 S shiftEq every WC density kreg
    (fun z hz=>pos z hz.2) (fun z _ hz=>by rw [V,hz,Real.sin_zero,zero_mul])
    (fun z _ hz=>by rw [V,hz,Real.sin_pi,zero_mul]) (fun x y _=>by simpa [horizontalReflect] using kl (x,y))
    (fun x y _=>kr (x,y)) Ereg (fun x y hy=>by simpa [horizontalReflect] using el (x,y) ⟨mem_univ _,hy⟩)
    (fun x y hy=>er (x,y) ⟨mem_univ _,hy⟩) Vs.contDiffOn ys.contDiffOn hp

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
