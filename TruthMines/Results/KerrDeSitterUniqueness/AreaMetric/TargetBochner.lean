module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.TargetSquares
import Mathlib.Tactic

/-! # The target-energy Bochner identity and scalar differential inequality (R3) -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Topology ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem lap_congr (μ : ℝ) (k l : OrbitPlane→ℝ) {f g : OrbitPlane→ℝ}
    {p : OrbitPlane} (E : f=ᶠ[𝓝 p] g) : lap μ k l f p=lap μ k l g p := by
  have dd (v : OrbitPlane) : directional v (directional v f) p=directional v (directional v g) p :=
    directional_congr _ (E.eventuallyEq_nhds.mono fun q h=>directional_congr _ h)
  unfold lap conformalLaplacian conformalDot dxConformal dyConformal
  rw [dd,dd,directional_congr (Prolate.directions 0) E,directional_congr (Prolate.directions 1) E]

private theorem lap_linear (μ : ℝ) (k l : OrbitPlane→ℝ) {f g : OrbitPlane→ℝ}
    {p : OrbitPlane} (F : ContDiffAt ℝ 2 f p) (G : ContDiffAt ℝ 2 g p) (a : ℝ) :
    lap μ k l (fun q=>a*f q+g q) p=a*lap μ k l f p+lap μ k l g p := by
  have L:=conformalLap_linear μ a F G
  have D (i:OrbitSlot):=orbitD_linear a (F.differentiableAt (by norm_num)) (G.differentiableAt (by norm_num)) i
  unfold lap
  rw [L]
  simp only [dot_forms,dot,d,D]
  ring

private theorem lap_scale_fun (μ : ℝ) (k l : OrbitPlane→ℝ) {f : OrbitPlane→ℝ}
    {p : OrbitPlane} (F : ContDiffAt ℝ 2 f p) (a : ℝ) :
    lap μ k l (fun q=>a*f q) p=a*lap μ k l f p := by
  have zero : lap μ k l (fun _=>0) p=0 := by
    have dz (v:OrbitPlane) : directional v (fun _:OrbitPlane=>(0:ℝ))=(fun _=>0) :=
      funext fun _=>directional_const 0
    simp [lap,conformalLaplacian,conformalDot,dxConformal,dyConformal,dz]
  simpa only [zero,add_zero] using lap_linear μ k l F (g:=fun _=>0) contDiffAt_const a

private theorem lap_target {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane} (O : IsOpen Ω)
    (S : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p∈Ω)
    (V3 : ContDiffAt ℝ 3 F.axial p) (Y3 : ContDiffAt ℝ 3 F.twist p) :
    lap μ F.k (logDensity F) (energy μ F) p =
      2*lap μ F.k (logDensity F) (gradSq μ F.k (logRadius F)) p+
      (1/2:ℝ)*lap μ F.k (logDensity F) (spinSq μ F) p := by
  have N:=O.mem_nhds hp
  have v:=(S.positive _ hp).2
  have w : ContDiffAt ℝ 3 (logRadius F) p:=V3.log v.ne'
  have k : ContDiffAt ℝ 2 F.k p:=(S.Areg.contDiffAt N).add (w.of_le (by norm_num))
  have u : ContDiffAt ℝ 2 (gradSq μ F.k (logRadius F)) p := (scale_C k).mul (cd_dot μ (n:=2) w w)
  have J : ContDiffAt ℝ 2 (spinSq μ F) p := by
    unfold spinSq rotationSq
    simp only [div_eq_mul_inv]
    exact (scale_C k).mul ((cd_dot μ (n:=2) Y3 Y3).mul (((S.Vreg.contDiffAt N).pow 4).inv (pow_ne_zero 4 v.ne')))
  have E : energy μ F =ᶠ[𝓝 p] fun q=>2*gradSq μ F.k (logRadius F) q+(1/2:ℝ)*spinSq μ F q := by
    filter_upwards [N] with q hq
    rw [energy_eq_components μ F ((S.Vreg.contDiffAt (O.mem_nhds hq)).differentiableAt (by norm_num)) (S.positive _ hq).2]; ring
  rw [lap_congr μ F.k (logDensity F) E,lap_linear μ F.k (logDensity F) u (contDiffAt_const.mul J),
    lap_scale_fun μ F.k (logDensity F) J]

theorem target_energy_identity_of_components {F:Fields}{Ω:Set OrbitPlane}{μ Λ:ℝ}
    (hm:0<μ)(hΩ:IsOpen Ω)(S:F.Solves μ Λ Ω){y:OrbitPlane}(hp:y∈Ω)
    (hRic:AreaWarpedRicciComponents μ Λ F y)(V3:ContDiffAt ℝ 3 F.axial y)(Y3:ContDiffAt ℝ 3 F.twist y) :
    let w:=logRadius F; let e:=energy μ F y
    lap μ F.k (logDensity F) (energy μ F) y/2 =
      2*firstTargetSq μ F y+secondTargetSq μ F y/2+
      4*(gradSq μ F.k w y)^2+2*(spinPair μ F w y)^2+(spinSq μ F y)^2/4+
      (4*Λ/(F.axial y)^2)*e := by
  let w:=logRadius F; let l:=logDensity F
  have N:=hΩ.mem_nhds hp
  have u:=S.Ureg.contDiffAt N; have v:=S.Vreg.contDiffAt N
  have nv:=(S.positive _ hp).2; have Y:=S.Yreg.contDiffAt N
  have k : ContDiffAt ℝ 2 F.k y:=(S.Areg.contDiffAt N).add (v.log nv.ne')
  have W:=lapse_energy_identity_of_components hm hΩ S hp hRic V3
  have J:=spin_energy_identity_of_components hm hΩ S hp hRic Y3
  have L:=lap_target hΩ S hp V3 Y3
  have E:=energy_eq_components μ F (v.differentiableAt (by norm_num)) nv
  have D':=pairing_spinSq hm.ne' (k.differentiableAt (by norm_num)) v Y nv
  have JJ : spinSq μ F y=gradSq μ F.k F.twist y/(F.axial y)^4:=by unfold spinSq rotationSq gradSq; ring
  dsimp only at W J ⊢
  change lap μ F.k l (energy μ F) y/2=_
  calc _ = 2*(lap μ F.k l (gradSq μ F.k w) y/2)+(lap μ F.k l (spinSq μ F) y/2)/2 := by rw [L]; ring
       _ = _ := by
         rw [W,J,firstTarget_expand,secondTarget_expand,spinDerivativeSq_expand,E,D']
         dsimp only [w,l] at JJ ⊢
         rw [JJ]
         field_simp [nv.ne']
         ring


theorem target_energy_identity {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ : ℝ} (hm : 0<μ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S : F.Solves μ Λ Ω) (twist : F.IsShift μ shift Ω)
    (V3 : ContDiffAt ℝ 3 F.axial (proj (c p))) (Y3 : ContDiffAt ℝ 3 F.twist (proj (c p))) :
    let y:=proj (c p); let w:=logRadius F; let e:=energy μ F y
    lap μ F.k (logDensity F) (energy μ F) y/2 =
      2*firstTargetSq μ F y+secondTargetSq μ F y/2+
      4*(gradSq μ F.k w y)^2+2*(spinPair μ F w y)^2+(spinSq μ F y)^2/4+
      (4*Λ/(F.axial y)^2)*e := by
  exact target_energy_identity_of_components hm P.regular.isOpen S P.interior
    (fun i j=>WarpedChart.ricci_identity hm P S (twist_of_isShift twist P.interior) (.inl i) (.inl j)) V3 Y3

/-- Differential inequality for the actual target energy on every native
positive-cosmological-constant chart, without a bound on angular momentum. -/
theorem energy_subsolution {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ : ℝ} (hm : 0<μ) (hΛ : 0≤Λ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S : F.Solves μ Λ Ω) (twist : F.IsShift μ shift Ω)
    (V3 : ContDiffAt ℝ 3 F.axial (proj (c p))) (Y3 : ContDiffAt ℝ 3 F.twist (proj (c p))) :
    let y:=proj (c p)
    (energy μ F y)^2 ≤ drift μ (orbitRadius F) (energy μ F) y/areaScale F y := by
  let y:=proj (c p); let w:=logRadius F
  have N:=P.regular.isOpen.mem_nhds P.interior
  have U:=S.Ureg.contDiffAt N; have V:=S.Vreg.contDiffAt N
  obtain ⟨u,v⟩:=S.positive _ P.interior
  have dr : DifferentiableAt ℝ (orbitRadius F) y:=(U.mul V).differentiableAt (by norm_num)
  have H:=target_energy_identity hm P S twist V3 Y3
  have E:=energy_eq_components μ F (V.differentiableAt (by norm_num)) v
  have hn (f : OrbitPlane→ℝ) : 0≤conformalDot μ f f y := by simp only [dot_forms,dot,←sq]; positivity
  have W : 0≤gradSq μ F.k w y := mul_nonneg (Real.exp_nonneg _) (hn w)
  have J : 0≤spinSq μ F y := mul_nonneg (Real.exp_nonneg _) (div_nonneg (hn F.twist) (by positivity))
  have en : 0≤energy μ F y := by rw [E]; linarith
  have L : 0≤(4*Λ/(F.axial y)^2)*energy μ F y:=mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) en
  have form : lap μ F.k (logDensity F) (energy μ F) y=drift μ (orbitRadius F) (energy μ F) y/areaScale F y := by
    rw [lap_eq_drift dr (mul_ne_zero u.ne' v.ne')]
    unfold scale areaScale
    rw [show -(2:ℝ)*F.k y=-(2*F.k y) by ring,Real.exp_neg]; ring
  dsimp only at H ⊢
  rw [←form]
  change (energy μ F y)^2≤lap μ F.k (logDensity F) (energy μ F) y
  have A:=firstTarget_nonneg μ F y; have B:=secondTarget_nonneg μ F y
  rw [E]
  nlinarith only [H,A,B,L,sq_nonneg (spinPair μ F w y),
    sq_nonneg (2*gradSq μ F.k w y-spinSq μ F y/2)]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
