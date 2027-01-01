module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.EinsteinRicciEvaluation
import Mathlib.Tactic

/-! # The lapse-gradient Bochner equation at arbitrary spin (R5) -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Manifold Topology ContDiff Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

private theorem log_lap_rate {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane} (hΩ : IsOpen Ω)
    (S : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p∈Ω) (a : OrbitSlot) :
    orbitD a (lap μ F.k (logDensity F) (logRadius F)) p =
      (2*Λ/(F.axial p)^2)*orbitD a (logRadius F) p-orbitD a (spinSq μ F) p/2 := by
  have N:=hΩ.mem_nhds hp
  have Y:=S.Yreg.contDiffAt N
  have V:=S.Vreg.contDiffAt N
  have A:=S.Areg.contDiffAt N
  have v:=(S.positive _ hp).2.ne'
  have w : ContDiffAt ℝ 2 (logRadius F) p:=V.log v
  have K : ContDiffAt ℝ 2 F.k p := A.add w
  have ds : DifferentiableAt ℝ (conformalDot μ F.twist F.twist) p :=
    (cd_dot μ (n:=1) Y Y).differentiableAt (by norm_num)
  have dv4 : DifferentiableAt ℝ (fun x=>F.axial x^4) p := (V.differentiableAt (by norm_num)).pow 4
  have dj : DifferentiableAt ℝ (spinSq μ F) p := by
    unfold spinSq rotationSq
    simp only [div_eq_mul_inv]
    exact ((scale_C K).differentiableAt (by norm_num)).mul (ds.mul (dv4.inv (pow_ne_zero 4 v)))
  have φ : HasDerivAt (fun z:ℝ=> -Λ/z^2) (2*Λ/(F.axial p)^3) (F.axial p) := by
    convert (hasDerivAt_const (F.axial p) (-Λ)).div ((hasDerivAt_id _).pow 2) (pow_ne_zero 2 v) using 1
    · rfl
    · simp only [Pi.pow_apply,id_eq]; field_simp [v]; ring
  have E : lap μ F.k (logDensity F) (logRadius F) =ᶠ[𝓝 p] fun x=>(-(1/2:ℝ))*spinSq μ F x+(-Λ/(F.axial x)^2) := by
    filter_upwards [N] with z hz
    rw [log_lap hΩ S hz]; ring
  have D:=V.differentiableAt (by norm_num)
  have G : orbitD a (fun x=> -Λ/(F.axial x)^2) p= (2*Λ/(F.axial p)^3)*orbitD a F.axial p := dir_chain (v:=planarBasis a) D φ
  have W : orbitD a (logRadius F) p = (F.axial p)⁻¹*orbitD a F.axial p :=
    dir_chain (v:=planarBasis a) D (Real.hasDerivAt_log v)
  calc _=orbitD a (fun x=>(-(1/2:ℝ))*spinSq μ F x+(-Λ/(F.axial x)^2)) p:=directional_congr _ E
       _=_:=by
         rw [orbitD_linear _ (g:=fun x=> -Λ/(F.axial x)^2) dj (φ.differentiableAt.comp p D),G,W]
         field_simp [v]; ring

/-- The Hessian contribution includes the angular eigenvalue of the
actual warped Hessian. All sources are derived by differentiating the
field equations locally, not assumed as a Bochner formula. -/
theorem lapse_energy_identity_of_components {F:Fields}{Ω:Set OrbitPlane}{μ Λ:ℝ}
    (hm:0<μ)(hΩ:IsOpen Ω)(S:F.Solves μ Λ Ω){y:OrbitPlane}(hp:y∈Ω)
    (hRic:AreaWarpedRicciComponents μ Λ F y)(V3:ContDiffAt ℝ 3 F.axial y) :
    let w:=logRadius F
    lap μ F.k (logDensity F) (gradSq μ F.k w) y/2 =
      hessNorm μ F.k (logDensity F) w y+2*(gradSq μ F.k w y)^2+(spinPair μ F w y)^2/2+
      4*Λ/(F.axial y)^2*gradSq μ F.k w y-(pairing μ F w (spinSq μ F) y)/2 := by
  let w:=logRadius F
  have N:=hΩ.mem_nhds hp
  have U:=S.Ureg.contDiffAt N; have V:=S.Vreg.contDiffAt N; have A:=S.Areg.contDiffAt N
  obtain ⟨u,v⟩:=S.positive _ hp
  have kr : ContDiffAt ℝ 2 F.k y:=A.add (V.log v.ne')
  have rh : ContDiffAt ℝ 2 (orbitRadius F) y:=U.mul V
  have nr : orbitRadius F y≠0:=mul_ne_zero u.ne' v.ne'
  have w3 : ContDiffAt ℝ 3 w y:=V3.log v.ne'
  have B:=scalar_bochner hm.ne' kr rh nr w3
  have HH:=ricci_pair_gradient_of_components hm F y v hRic w
  have gx (i:OrbitSlot):=log_lap_rate hΩ S hp i
  have H : scale F.k y*conformalDot μ w (lap μ F.k (logDensity F) w) y =
      (2*Λ/(F.axial y)^2)*gradSq μ F.k w y - pairing μ F w (spinSq μ F) y/2 := by
    change scale F.k y*(μ⁻¹^2*(orbitD 0 w y*orbitD 0 (lap μ F.k (logDensity F) w) y)+orbitD 1 w y*orbitD 1 (lap μ F.k (logDensity F) w) y) = _
    rw [gx,gx]
    unfold pairing gradSq
    simp only [dot_forms,dot,d]
    dsimp only [w]
    ring
  dsimp only at B HH ⊢
  change lap μ F.k (logDensity F) (gradSq μ F.k w) y/2=_
  rw [B,HH,H]
  unfold pairing gradSq
  dsimp only [w]
  ring

theorem lapse_energy_identity {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ : ℝ} (hm : 0<μ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S : F.Solves μ Λ Ω) (twist : ∀ i, orbitD i shift (proj (c p)) =
      F.lapse (proj (c p))/F.axial (proj (c p))*starRotation μ F.axial F.twist (proj (c p)) i)
    (V3 : ContDiffAt ℝ 3 F.axial (proj (c p))) :
    let y:=proj (c p)
    let w:=logRadius F
    lap μ F.k (logDensity F) (gradSq μ F.k w) y/2 =
      hessNorm μ F.k (logDensity F) w y+2*(gradSq μ F.k w y)^2+(spinPair μ F w y)^2/2+
      4*Λ/(F.axial y)^2*gradSq μ F.k w y-(pairing μ F w (spinSq μ F) y)/2 := by
  exact lapse_energy_identity_of_components hm P.regular.isOpen S P.interior
    (fun i j=>WarpedChart.ricci_identity hm P S twist (.inl i) (.inl j)) V3


end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
