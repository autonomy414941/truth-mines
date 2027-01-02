module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SpinNormCalculus
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LapseBochner
import Mathlib.Tactic

/-! # Rotation-gradient Bochner identity for the native twist one-form (R4) -/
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

/-- Horizontal components of the covariant derivative of j=V⁻²dY,
with the scalar common factor V⁻² removed. -/
def spinHess (μ : ℝ) (F : Fields) (p : OrbitPlane) (i j : OrbitSlot) :=
  orbitHess (conformalBase μ F.k) F.twist i j p-2*d (logRadius F) p i*d F.twist p j

/-- The horizontal two-tensor and normalized angular component are both
included in the Hilbert--Schmidt norm. -/
def spinDerivativeSq (μ : ℝ) (F : Fields) (p : OrbitPlane) : ℝ :=
  (scale F.k p/(F.axial p)^2)^2*
    (sqnorm μ (spinHess μ F p)+(conformalDot μ (logDensity F) F.twist p)^2)

theorem spinDerivativeSq_expand (μ : ℝ) (F : Fields) (p : OrbitPlane) :
    spinDerivativeSq μ F p =
      (hessNorm μ F.k (logDensity F) F.twist p-4*hessPair μ F.k F.twist (logRadius F) F.twist p+
        4*gradSq μ F.k (logRadius F) p*gradSq μ F.k F.twist p)/(F.axial p)^4 := by
  unfold spinDerivativeSq spinHess hessNorm hessPair gradSq sqnorm contract dot
  simp only [dot_forms,dot,div_eq_mul_inv]
  ring

private theorem pairing_congr {μ : ℝ} {F : Fields} (u : OrbitPlane→ℝ)
    {f g : OrbitPlane→ℝ} {p : OrbitPlane} (h : f=ᶠ[𝓝 p] g) :
    pairing μ F u f p=pairing μ F u g p := by
  unfold pairing conformalDot dxConformal dyConformal
  rw [directional_congr (Prolate.directions 0) h,directional_congr (Prolate.directions 1) h]

private theorem pairing_scale {μ : ℝ} {F : Fields} (u : OrbitPlane→ℝ)
    {f : OrbitPlane→ℝ} {p : OrbitPlane} (df : DifferentiableAt ℝ f p) (c : ℝ) :
    pairing μ F u (fun x=>c*f x) p=c*pairing μ F u f p := by
  unfold pairing
  have der : HasDerivAt (fun x:ℝ=>c*x) c (f p) := by simpa using (hasDerivAt_id (f p)).const_mul c
  rw [dot_chain_right μ u df der]; ring

theorem spin_energy_identity_of_components {F:Fields}{Ω:Set OrbitPlane}{μ Λ:ℝ}
    (hm:0<μ)(hΩ:IsOpen Ω)(S:F.Solves μ Λ Ω){y:OrbitPlane}(hp:y∈Ω)
    (hRic:AreaWarpedRicciComponents μ Λ F y)(Y3:ContDiffAt ℝ 3 F.twist y) :
    let w:=logRadius F; let l:=logDensity F; let C:=Λ/(F.axial y)^2
    lap μ F.k l (spinSq μ F) y/2 =
      spinDerivativeSq μ F y + 4*hessPair μ F.k w F.twist F.twist y/(F.axial y)^4+
      4*gradSq μ F.k w y*spinSq μ F y+2*(spinPair μ F w y)^2+
      (3/2:ℝ)*(spinSq μ F y)^2+4*C*spinSq μ F y := by
  let w:=logRadius F; let l:=logDensity F; let z:=gradSq μ F.k F.twist
  have N:=hΩ.mem_nhds hp
  have U:=S.Ureg.contDiffAt N; have V:=S.Vreg.contDiffAt N; have A:=S.Areg.contDiffAt N
  obtain ⟨u,v⟩:=S.positive _ hp
  have dw : ContDiffAt ℝ 2 w y:=V.log v.ne'
  have dk : ContDiffAt ℝ 2 F.k y:=A.add dw
  have d1:=dk.differentiableAt (by norm_num)
  have Y2 : ContDiffAt ℝ 2 F.twist y:=Y3.of_le (by norm_num)
  have dr : ContDiffAt ℝ 2 (orbitRadius F) y:=U.mul V
  have nr : orbitRadius F y≠0:=mul_ne_zero u.ne' v.ne'
  have dwy : DifferentiableAt ℝ (pairing μ F w F.twist) y :=
    ((scale_C dk).differentiableAt (by norm_num)).mul ((cd_dot μ (n:=1) dw Y2).differentiableAt (by norm_num))
  have E : lap μ F.k l F.twist =ᶠ[𝓝 y] fun x=>4*pairing μ F w F.twist x := by
    filter_upwards [N] with x hx
    exact twist_lap hΩ S hx
  have Yrate : pairing μ F F.twist (lap μ F.k l F.twist) y =
      4*(hessPair μ F.k w F.twist F.twist y+hessPair μ F.k F.twist w F.twist y) := by
    rw [pairing_congr F.twist E, pairing_scale F.twist dwy, pairing_d_pairing hm.ne' d1 dw Y2,
      hessPair_swap hm.ne' d1 Y2 F.twist w]
  have Zrate : pairing μ F w z y=2*hessPair μ F.k F.twist w F.twist y := by
    change pairing μ F w (pairing μ F F.twist F.twist) y=_
    rw [pairing_d_pairing hm.ne' d1 Y2 Y2]; ring
  have B:=scalar_bochner hm.ne' dk dr nr Y3
  have HH:=ricci_pair_gradient_of_components hm F y v hRic F.twist
  dsimp only at B HH
  change lap μ F.k l z y/2=hessNorm μ F.k l F.twist y+_+pairing μ F F.twist (lap μ F.k l F.twist) y at B
  rw [HH,Yrate] at B
  have J : spinSq μ F y=z y/(F.axial y)^4 := by unfold spinSq z gradSq rotationSq; ring
  have YY : spinPair μ F F.twist y=z y/(F.axial y)^2:=rfl
  have H:=spinSq_lap hΩ S hp Y3
  dsimp only at H ⊢
  change lap μ F.k l (spinSq μ F) y=expWeight (-4) w y*(lap μ F.k l z y+z y*(_-_)-8*pairing μ F w z y) at H
  change lap μ F.k l (spinSq μ F) y/2=_
  calc _ = expWeight (-4) w y*(lap μ F.k l z y/2+z y*(8*gradSq μ F.k w y-2*lap μ F.k l w y)-
             4*pairing μ F w z y) := by rw [H]; ring
       _ = _ := by
         rw [B,Zrate,log_lap hΩ S hp,square_weight F v,
           spinDerivativeSq_expand,J,YY]
         change _=(_-4*hessPair μ F.k F.twist w F.twist y+4*gradSq μ F.k w y*z y)/_+
           4*hessPair μ F.k w F.twist F.twist y/_+4*gradSq μ F.k w y*(z y/_)+
           2*(spinPair μ F w y)^2+_+_
         unfold spinPair
         dsimp only [w,l,z]
         field_simp [v.ne']
         ring

theorem spin_energy_identity {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ : ℝ} (hm : 0<μ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S : F.Solves μ Λ Ω) (twist : ∀ i, orbitD i shift (proj (c p)) =
      F.lapse (proj (c p))/F.axial (proj (c p))*starRotation μ F.axial F.twist (proj (c p)) i)
    (Y3 : ContDiffAt ℝ 3 F.twist (proj (c p))) :
    let y:=proj (c p); let w:=logRadius F; let l:=logDensity F; let C:=Λ/(F.axial y)^2
    lap μ F.k l (spinSq μ F) y/2 =
      spinDerivativeSq μ F y + 4*hessPair μ F.k w F.twist F.twist y/(F.axial y)^4+
      4*gradSq μ F.k w y*spinSq μ F y+2*(spinPair μ F w y)^2+
      (3/2:ℝ)*(spinSq μ F y)^2+4*C*spinSq μ F y := by
  exact spin_energy_identity_of_components hm P.regular.isOpen S P.interior
    (fun i j=>WarpedChart.ricci_identity hm P S twist (.inl i) (.inl j)) Y3


end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
