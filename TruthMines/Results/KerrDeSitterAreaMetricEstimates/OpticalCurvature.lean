module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.OrbitCovectors
import Mathlib.Tactic

/-! # The signed optical curvature tensor of the axisymmetric area metric

The optical metric of the actual orbit chart is simultaneously
ρ⁻² ĝ and U⁻² h. Its wavefront speed in the area metric is ρ=UV.
The crucial sign K ĝ + Hess ρ/ρ is a positive quadratic form for
arbitrarily rotating solutions. This assertion is not inferred from
nonnegative curvature of ĝ alone. -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Topology ContDiff Manifold Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Optical
open OrbitCovectors
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

def rotateCov (μ : ℝ) (u : CoV) (i : OrbitSlot) := if i=0 then μ*u 1 else -μ⁻¹*u 0

private theorem scaled_energy (μ : ℝ) (F : Fields) {p : OrbitPlane}
    (dV : DifferentiableAt ℝ F.axial p) (v : 0<F.axial p) :
    energy μ F p*Real.exp (2*F.k p)=
      2*dot μ (d (logRadius F) p) (d (logRadius F) p)+
      dot μ (rotationComponent F p) (rotationComponent F p)/2 := by
  have dw : DifferentiableAt ℝ (logRadius F) p:=dV.log v.ne'
  have der : HasDerivAt (fun z:ℝ=>2*z) 2 (logRadius F p) := by simpa using (hasDerivAt_id (logRadius F p)).const_mul (2:ℝ)
  have dA (i : OrbitSlot) : orbitD i (Routhian.logAxial F.axial) p=2*orbitD i (logRadius F) p :=
    dir_chain (v:=planarBasis i) dw der
  have dt : conformalDot μ (Routhian.logAxial F.axial) (Routhian.logAxial F.axial) p =
      4*conformalDot μ (logRadius F) (logRadius F) p := by
    simp only [dot_forms,dot,d,dA]; ring
  have eg : Real.exp (-(2*Routhian.logAxial F.axial p)) = ((F.axial p)^4)⁻¹ := by
    unfold Routhian.logAxial
    rw [show -(2*(2*Real.log (F.axial p)))= -Real.log ((F.axial p)^4) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_neg,Real.exp_log (pow_pos v 4)]
  unfold energy areaScale
  rw [dt,eg,dot_forms,dot_forms]
  unfold rotationComponent dot d
  field_simp [(Real.exp_pos (2*F.k p)).ne',v.ne']
  ring

private theorem rotate_square {μ : ℝ} (hm : μ≠0) (u : CoV) (i j : OrbitSlot) :
    flatBaseEntry μ i j*dot μ u u-u i*u j=rotateCov μ u i*rotateCov μ u j := by
  fin_cases i <;> fin_cases j <;> norm_num [flatBaseEntry,dot,rotateCov]
  all_goals field_simp [hm]
  all_goals ring

theorem baseRic_gaussian {μ : ℝ} (hm : μ≠0) {F : Fields} {p : OrbitPlane}
    (hk : ContDiffAt ℝ 2 F.k p) (i j : OrbitSlot) :
    horizontalRic (conformalBase μ F.k) p i j=gaussianCurvature μ F p*conformalBase μ F.k p j i := by
  rw [conformal_base_ric hm hk,conformalBase_entry]
  change -conformalLaplacian μ F.k p*flatBaseEntry μ i j=
    -(conformalLaplacian μ F.k p/Real.exp (2*F.k p))*(flatBaseEntry μ i j*Real.exp (2*F.k p))
  field_simp [(Real.exp_pos (2*F.k p)).ne']

def opticalTensor (μ : ℝ) (F : Fields) (p : OrbitPlane) (i j : OrbitSlot) :=
  gaussianCurvature μ F p*conformalBase μ F.k p j i+
    orbitHess (conformalBase μ F.k) (orbitRadius F) i j p/orbitRadius F p

/-- Actual Ricci and trace equations give the full optical tensor, not just
its trace or a statement along one specially selected meridian. -/
theorem tensor_identity {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ : ℝ} (hm : 0<μ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S : F.Solves μ Λ Ω) (shiftEq : F.IsShift μ shift Ω) (i j : OrbitSlot) :
    let y:=proj (c p); let a:=rotateCov μ (d (logRadius F) y); let b:=rotateCov μ (rotationComponent F y)
    opticalTensor μ F y i j=2*a i*a j+b i*b j/2 := by
  let y:=proj (c p)
  have N:=P.regular.isOpen.mem_nhds P.interior
  have V:=S.Vreg.contDiffAt N;have nv:=(S.positive _ P.interior).2
  have K:=area_gaussian_eq P.regular.isOpen S P.interior
  have kr : ContDiffAt ℝ 2 F.k y:=(S.Areg.contDiffAt N).add (V.log nv.ne')
  have R:=horizontal_area_Ricci hm P S (twist_of_isShift shiftEq P.interior) i j
  have E:=scaled_energy μ F (V.differentiableAt (by norm_num)) nv
  dsimp only at R ⊢
  rw [baseRic_gaussian hm.ne' kr] at R
  change opticalTensor μ F y i j=_
  calc _ = (2*gaussianCurvature μ F y-2*Λ/(F.axial y)^2)*conformalBase μ F.k y j i-
             2*d (logRadius F) y i*d (logRadius F) y j-rotationComponent F y i*rotationComponent F y j/2 := by
             unfold opticalTensor; linear_combination -R
       _ = _ := by
         rw [K,conformalBase_entry]
         have A:=rotate_square hm.ne' (d (logRadius F) y) i j
         have B:=rotate_square hm.ne' (rotationComponent F y) i j
         dsimp only [y] at *
         linear_combination flatBaseEntry μ i j*E+2*A+B/2

/-- In particular every horizontal tangent, regardless of its direction,
has nonnegative optical curvature. -/
theorem curvature_nonneg {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ : ℝ} (hm : 0<μ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S : F.Solves μ Λ Ω) (shiftEq : F.IsShift μ shift Ω) (v : OrbitSlot→ℝ) :
    0 ≤ ∑ i, ∑ j, v i*v j*opticalTensor μ F (proj (c p)) i j := by
  let y:=proj (c p); let a:=rotateCov μ (d (logRadius F) y); let b:=rotateCov μ (rotationComponent F y)
  calc (0:ℝ) ≤ 2*(v 0*a 0+v 1*a 1)^2+(v 0*b 0+v 1*b 1)^2/2 := by positivity
       _ = _ := by simp only [Fin.sum_univ_two,tensor_identity hm P S shiftEq]; dsimp only [a,b,y]; ring

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Optical
