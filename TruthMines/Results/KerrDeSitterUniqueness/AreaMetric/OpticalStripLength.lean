module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalExpansionFocusing
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalRectangularStrip
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.InitialAreaExpansion
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.MinimalLocus
import Mathlib.Tactic

/-! # Length comparison on the actual compact optical strip

Focusing is local where the two positive radii give regular fields.
Integrating in time at each interior meridian parameter gives the
pointwise speed comparison; the axis endpoints contribute zero
speed. The length estimate consequently uses the original continuous
completion density, not a smoothness assumption for the degenerate
metric on its boundary. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Bochner
local notation "Plane" => (ℝ × ℝ)
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)

theorem conformal_acceleration_congr {b k:Plane→ℝ}{p:Plane}
    (e:b=ᶠ[𝓝 p] k)(μ:ℝ)(v:Plane):
    conformalAcceleration μ b p v=conformalAcceleration μ k p v:=by
  unfold conformalAcceleration
  have d(i:OrbitSlot):orbitD i b p=orbitD i k p:=by
    change directional (planarBasis i) b p=directional (planarBasis i) k p
    exact directional_congr _ e
  rw [directional_congr _ e,d 0,d 1]

private theorem squaredMeridianSpeed_differentiable {μ:ℝ}{F:Fields}{φ:Plane→Plane}{z:Plane}
    (reg:ContDiffAt ℝ 2 φ z)(hk:DifferentiableAt ℝ F.k (φ z)):
    DifferentiableAt ℝ (squaredMeridianSpeed μ F φ) z := by
  have A:=hk.comp z (reg.differentiableAt (by norm_num))
  have B:=(planeD_regular reg 0).differentiableAt (by norm_num)
  have H: DifferentiableAt ℝ
      (fun w=>Real.exp (2*F.k (φ w))*(μ^2*(planeD 0 φ w).1*(planeD 0 φ w).1+
        (planeD 0 φ w).2*(planeD 0 φ w).2)) z:=
    (A.const_mul 2).exp.mul (((B.fst.const_mul (μ^2)).mul B.fst).add (B.snd.mul B.snd))
  convert H using 1;funext w
  simp only [squaredMeridianSpeed,metric_pair_comparison,conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem optical_strip_length_nonincrease {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift b:Plane→ℝ}
    {Ω K:Set Plane}{μ Λ δ:ℝ}(hm:0<μ)(δ0:0<δ)
    (S:F.Solves μ Λ Ω)(shiftEq:F.IsShift μ shift Ω)
    (every:∀q∈Ω,∃p:X,proj (c p)=q∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ))
    (hF:ContinuousOn (completionDensity F) K)
    {φ:Plane→Plane}{β:ℝ→Plane}
    (reg:∀z∈Icc 0 1×ˢIoo (-δ) δ,ContDiffAt ℝ 3 φ z)
    (βreg:∀s∈Icc 0 1,ContDiffAt ℝ 1 β s)
    (βimg:MapsTo β (Icc 0 1) K)
    (im:MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) K)
    (inner:MapsTo φ (Ioo 0 1×ˢIoo (-δ) δ) Ω)
    (nz:∀z∈Icc 0 1×ˢIoo (-δ) δ,planeD 0 φ z≠0)
    (axis:∀t∈Ioo (-δ) δ,F.axial (φ (0,t))=0∧F.axial (φ (1,t))=0)
    (eq:∀z∈Ioo 0 1×ˢIoo (-δ) δ,b=ᶠ[𝓝 (φ z)] fun q=>F.k q-Real.log (orbitRadius F q))
    (native:∀z∈Icc 0 1×ˢIoo (-δ) δ,
      planeD 1 (planeD 1 φ) z=conformalAcceleration μ b (φ z) (planeD 1 φ z)∧
      conformalAreaPair μ b (φ z) (planeD 1 φ z) (planeD 1 φ z)=1∧
      conformalAreaPair μ b (φ z) (planeD 0 φ z) (planeD 1 φ z)=0)
    (init:∀s∈Icc 0 1,φ (s,0)=β s∧planeD 0 φ (s,0)=deriv β s)
    (initE:∀s∈Ioo 0 1,orbitD 1 (squaredMeridianSpeed μ F φ) (s,0)=0)
    (t:ℝ)(ht:0≤t)(htδ:t<δ):
    (∫s in (0:ℝ)..1,areaSpeed μ F (φ (s,t)) (deriv (fun u=>φ (u,t)) s))≤
      ∫s in (0:ℝ)..1,areaSpeed μ F (β s) (deriv β s) := by
  let W:=Ioo (0:ℝ) 1×ˢIoo (-δ) δ
  let Wc:=Icc (0:ℝ) 1×ˢIoo (-δ) δ
  let E:=squaredMeridianSpeed μ F φ
  let G:=meridianOpticalExpansion μ F φ
  have Wopen:IsOpen W:=isOpen_Ioo.prod isOpen_Ioo
  have sub:W⊆Wc:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have time0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr δ0,δ0⟩
  have time:t∈Ioo (-δ) δ:=⟨(neg_lt_zero.mpr δ0).trans_le ht,htδ⟩
  have Epos(z:Plane)(hz:z∈W):0<E z:=squared_speed_positive hm.ne' (nz _ (sub hz))
  have rpos(z:Plane)(hz:z∈W):0<orbitRadius F (φ z):=
    mul_pos (S.positive _ (inner hz)).1 (S.positive _ (inner hz)).2
  have focus(z:Plane)(hz:z∈W):DifferentiableAt ℝ G z∧orbitD 1 G z≤0:=by
    obtain ⟨p,hp,⟨P⟩⟩:=every _ (inner hz)
    have U:∀ᶠ w in 𝓝 z,w∈W:=Wopen.mem_nhds hz
    have eq0(w:Plane)(hw:w∈W):b (φ w)=F.k (φ w)-Real.log (orbitRadius F (φ w)):=
      (eq w hw).self_of_nhds
    have un:∀ᶠ w in 𝓝 z,conformalAreaPair μ (fun q=>F.k q-Real.log (orbitRadius F q))
        (φ w) (planeD 1 φ w) (planeD 1 φ w)=1:=U.mono fun w hw=>by
      unfold conformalAreaPair;dsimp only;rw [←eq0 w hw];exact (native _ (sub hw)).2.1
    have ort:∀ᶠ w in 𝓝 z,conformalAreaPair μ (fun q=>F.k q-Real.log (orbitRadius F q))
        (φ w) (planeD 0 φ w) (planeD 1 φ w)=0:=U.mono fun w hw=>by
      unfold conformalAreaPair;dsimp only;rw [←eq0 w hw];exact (native _ (sub hw)).2.2
    have geo:∀ᶠ w in 𝓝 z,planeD 1 (planeD 1 φ) w=
        conformalAcceleration μ (fun q=>F.k q-Real.log (orbitRadius F q)) (φ w) (planeD 1 φ w):=
      U.mono fun w hw=>(native _ (sub hw)).1.trans (conformal_acceleration_congr (eq _ hw) _ _)
    exact actual_expansion_focusing hm P S shiftEq hp.symm (reg _ (sub hz)) (nz _ (sub hz)) un ort geo
  have Ed(z:Plane)(hz:z∈W):DifferentiableAt ℝ E z:=by
    obtain ⟨p,hp,⟨P⟩⟩:=every _ (inner hz)
    have hv:0<F.axial (φ z):=(S.positive _ (inner hz)).2
    have ho:=P.regular.isOpen.mem_nhds (inner hz)
    have k:ContDiffAt ℝ 2 F.k (φ z):=(S.Areg.contDiffAt ho).add ((S.Vreg.contDiffAt ho).log hv.ne')
    exact squaredMeridianSpeed_differentiable ((reg _ (sub hz)).of_le (by norm_num)) (k.differentiableAt (by norm_num))
  have speed(s:ℝ)(hs:s∈Ioo 0 1):E (s,t)≤E (s,0):=by
    have U(u:ℝ)(hu:u∈Icc (0:ℝ) t):u∈Ioo (-δ) δ:=⟨(neg_lt_zero.mpr δ0).trans_le hu.1,hu.2.trans_lt htδ⟩
    have dG(u:ℝ)(hu:u∈Icc (0:ℝ) t):HasDerivAt (fun v=>G (s,v)) (orbitD 1 G (s,u)) u:=
      orbitD_time_section (focus (s,u) ⟨hs,U u hu⟩).1
    have GC:ContinuousOn (fun v=>G (s,v)) (Icc 0 t):=fun u hu=>(dG u hu).continuousAt.continuousWithinAt
    have Ga:AntitoneOn (fun v=>G (s,v)) (Icc 0 t):=by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) GC
      · intro u hu;rw [interior_Icc] at hu
        exact (dG u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
      · intro u hu;rw [interior_Icc] at hu
        rw [(dG u (Ioo_subset_Icc_self hu)).deriv]
        exact (focus _ ⟨hs,U _ (Ioo_subset_Icc_self hu)⟩).2
    have G0:G (s,0)=0:=by unfold G meridianOpticalExpansion;rw [initE s hs,zero_div]
    have Eder(u:ℝ)(hu:u∈Icc (0:ℝ) t):HasDerivAt (fun v=>E (s,v)) (orbitD 1 E (s,u)) u:=
      orbitD_time_section (Ed _ ⟨hs,U _ hu⟩)
    have EC:ContinuousOn (fun v=>E (s,v)) (Icc 0 t):=fun u hu=>(Eder u hu).continuousAt.continuousWithinAt
    have Ea:AntitoneOn (fun v=>E (s,v)) (Icc 0 t):=by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) EC
      · intro u hu;rw [interior_Icc] at hu
        exact (Eder u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
      · intro u hu;rw [interior_Icc] at hu
        have h:=Ioo_subset_Icc_self hu
        rw [(Eder u h).deriv]
        have Q:G (s,u)≤0:=(Ga ⟨le_rfl,ht⟩ h h.1).trans_eq G0
        have pos:0<2*(orbitRadius F (φ (s,u)))^2*E (s,u):=
          mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (rpos _ ⟨hs,U _ h⟩))) (Epos _ ⟨hs,U _ h⟩)
        change orbitD 1 E (s,u)/(2*(orbitRadius F (φ (s,u)))^2*E (s,u))≤0 at Q
        exact ((div_nonpos_iff.mp Q).resolve_left (fun h=>pos.not_ge h.2)).1
    exact Ea ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  have sliced(s:ℝ)(hs:s∈Icc 0 1):HasDerivAt (fun u=>φ (u,t)) (planeD 0 φ (s,t)) s:=
    planeD_space_section ((reg _ ⟨hs,time⟩).differentiableAt (by norm_num))
  have BS(s:ℝ)(hs:s∈Icc 0 1):areaSpeed μ F (φ (s,t)) (deriv (fun u=>φ (u,t)) s)≤
      areaSpeed μ F (β s) (deriv β s):=by
    rw [(sliced s hs).deriv,←(init s hs).1,←(init s hs).2]
    rcases eq_or_lt_of_le hs.1 with e|h0
    · have s0:s=0:=e.symm
      subst s
      simp [areaSpeed,completionDensity_axis F (axis t time).1,completionDensity_axis F (axis 0 time0).1]
    rcases eq_or_lt_of_le hs.2 with e|h1
    · subst s
      simp [areaSpeed,completionDensity_axis F (axis t time).2,completionDensity_axis F (axis 0 time0).2]
    have H:=speed s ⟨h0,h1⟩
    have V(u:ℝ)(hu:u∈Ioo (-δ) δ):0<F.axial (φ (s,u)):=(S.positive _ (inner ⟨⟨h0,h1⟩,hu⟩)).2
    change areaMetric μ F (φ (s,t)) (planeD 0 φ (s,t)) (planeD 0 φ (s,t))≤
      areaMetric μ F (φ (s,0)) (planeD 0 φ (s,0)) (planeD 0 φ (s,0)) at H
    rw [←areaSpeed_sq μ F (V t time),←areaSpeed_sq μ F (V 0 time0)] at H
    nlinarith only [H,areaSpeed_nonneg μ F (φ (s,t)) (planeD 0 φ (s,t)),
      areaSpeed_nonneg μ F (φ (s,0)) (planeD 0 φ (s,0))]
  have r(s:ℝ)(hs:s∈Icc 0 1):ContDiffAt ℝ 1 (fun u=>φ (u,t)) s:=
    ((reg _ ⟨hs,time⟩).of_le (by norm_num:(1:ℕ∞ω)≤3)).comp s (contDiffAt_id.prodMk contDiffAt_const)
  have C:=speed_continuous μ F hF r (fun s hs=>im ⟨hs,time⟩)
  have B:=speed_continuous μ F hF βreg βimg
  exact intervalIntegral.integral_mono_on zero_le_one
    (C.intervalIntegrable_of_Icc zero_le_one) (B.intervalIntegrable_of_Icc zero_le_one) BS

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
