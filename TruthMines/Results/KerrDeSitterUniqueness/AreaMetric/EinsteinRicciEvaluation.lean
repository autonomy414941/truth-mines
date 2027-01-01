module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedBochner
import Mathlib.Tactic

/-! # Evaluation of the native area Ricci curvature on actual gradients -/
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

abbrev logDensity (F:Fields) (p : OrbitPlane):=Real.log (orbitRadius F p)
def pairing (μ : ℝ) (F:Fields) (f g : OrbitPlane→ℝ) (y:OrbitPlane) := scale F.k y*conformalDot μ f g y
def spinPair (μ : ℝ) (F:Fields) (f : OrbitPlane→ℝ) (y:OrbitPlane) := pairing μ F f F.twist y/(F.axial y)^2
def spinSq (μ : ℝ) (F:Fields) (y:OrbitPlane) := scale F.k y*rotationSq μ F y

private theorem scaled_trace {μ : ℝ} (hm : μ≠0) (s : ℝ) (v : CoV) :
    contract μ (fun i j=>flatBaseEntry μ i j*s) v v = s*dot μ v v := by
  unfold contract dot flatBaseEntry
  norm_num
  field_simp [hm]

private theorem quadratic (μ a b c : ℝ) (u v w : CoV) (B : Mat) :
    contract μ (fun i j=>a*u i*u j+b*v i*v j+c*B i j) w w =
      a*(dot μ u w)^2+b*(dot μ v w)^2+c*contract μ B w w := by
  unfold contract dot; ring

/-- The actual horizontal components of the warped area metric's
Ricci tensor. This is an equality of fields and coordinate
curvature, not an extra model or curvature-sign assumption. -/
abbrev AreaWarpedRicciComponents (μ Λ:ℝ)(F:Fields)(p:OrbitPlane):Prop:=
  ∀ i j:OrbitSlot,
    WarpedChart.ricci (conformalBase μ F.k) (orbitRadius F) p (.inl i) (.inl j)=
      2*d (logRadius F) p i*d (logRadius F) p j+
        rotationComponent F p i*rotationComponent F p j/2+
        2*Λ/(F.axial p)^2*conformalBase μ F.k p j i

theorem ricci_pair_gradient_of_components {μ Λ:ℝ}(hm:0<μ)(F:Fields)(y:OrbitPlane)
    (hV:0<F.axial y)(hRic:AreaWarpedRicciComponents μ Λ F y)(f:OrbitPlane→ℝ):
    (scale F.k y)^2*contract μ
       (fun i j=>WarpedChart.ricci (conformalBase μ F.k) (orbitRadius F) y (.inl i) (.inl j)) (d f y) (d f y) =
       2*(pairing μ F (logRadius F) f y)^2+(spinPair μ F f y)^2/2+
       (2*Λ/(F.axial y)^2)*gradSq μ F.k f y := by
  have rhs (i j:OrbitSlot) : WarpedChart.ricci (conformalBase μ F.k) (orbitRadius F) y (.inl i) (.inl j) =
      2*d (logRadius F) y i*d (logRadius F) y j +
        (1/2:ℝ)*rotationComponent F y i*rotationComponent F y j+
        (2*Λ/(F.axial y)^2)*(flatBaseEntry μ i j*Real.exp (2*F.k y)) := by
    rw [hRic i j,conformalBase_entry]
    ring
  have HJ : dot μ (rotationComponent F y) (d f y)=conformalDot μ f F.twist y/(F.axial y)^2 := by
    rw [dot_forms]; unfold rotationComponent dot d; ring
  dsimp only
  change (scale F.k y)^2*contract μ (fun i j=>WarpedChart.ricci (conformalBase μ F.k) (orbitRadius F) y (.inl i) (.inl j)) (d f y) (d f y)=_
  have T : (fun i j=>WarpedChart.ricci (conformalBase μ F.k) (orbitRadius F) y (.inl i) (.inl j)) =
      (fun i j=>2*d (logRadius F) y i*d (logRadius F) y j+(1/2:ℝ)*rotationComponent F y i*rotationComponent F y j+
        (2*Λ/(F.axial y)^2)*(flatBaseEntry μ i j*Real.exp (2*F.k y))) :=funext fun i=>funext fun j=>rhs i j
  rw [T]
  rw [quadratic,scaled_trace hm.ne',HJ]
  change (scale F.k y)^2*_=2*(scale F.k y*dot μ (d (logRadius F) y) (d f y))^2+
    ((scale F.k y*conformalDot μ f F.twist y)/(F.axial y)^2)^2/2+
    (2*Λ/(F.axial y)^2)*(scale F.k y*dot μ (d f y) (d f y))
  unfold scale
  rw [show -(2:ℝ)*F.k y=-(2*F.k y) by ring,Real.exp_neg]
  field_simp [(Real.exp_pos (2*F.k y)).ne',hV.ne']

theorem ricci_pair_gradient {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ : ℝ} (hm : 0<μ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S : F.Solves μ Λ Ω) (twist : ∀ i, orbitD i shift (proj (c p)) =
      F.lapse (proj (c p))/F.axial (proj (c p))*starRotation μ F.axial F.twist (proj (c p)) i)
    (f : OrbitPlane→ℝ) :
    let y:=proj (c p)
    (scale F.k y)^2*contract μ
       (fun i j=>WarpedChart.ricci (conformalBase μ F.k) (orbitRadius F) y (.inl i) (.inl j)) (d f y) (d f y) =
       2*(pairing μ F (logRadius F) f y)^2+(spinPair μ F f y)^2/2+
       (2*Λ/(F.axial y)^2)*gradSq μ F.k f y := by
  apply ricci_pair_gradient_of_components hm F (proj (c p)) (S.positive _ P.interior).2
  intro i j
  exact WarpedChart.ricci_identity hm P S twist (.inl i) (.inl j)

theorem log_lap {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane} (hΩ : IsOpen Ω)
    (S : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p∈Ω) :
    lap μ F.k (logDensity F) (logRadius F) p =
      -Λ/(F.axial p)^2-spinSq μ F p/2 := by
  obtain ⟨u,v⟩:=S.positive _ hp
  have U:=(S.Ureg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)
  have V:=S.Vreg.contDiffAt (hΩ.mem_nhds hp)
  have w : ContDiffAt ℝ 2 (logRadius F) p:=V.log v.ne'
  have n : orbitRadius F p≠0:=mul_ne_zero u.ne' v.ne'
  rw [lap_identifies_warped U (V.differentiableAt (by norm_num)) n w,
    warpedLap_eq_drift U (V.differentiableAt (by norm_num)) n w,logRadius_drift hΩ S hp]
  have E : Real.exp (2*F.k p)=Real.exp (2*F.conformal p)*F.axial p^2:=areaScale_eq F v
  unfold spinSq rotationSq scale areaScale
  rw [show -(2:ℝ)*F.k p=-(2*F.k p) by ring,Real.exp_neg,E]
  field_simp [(Real.exp_pos (2*F.conformal p)).ne',v.ne']

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
