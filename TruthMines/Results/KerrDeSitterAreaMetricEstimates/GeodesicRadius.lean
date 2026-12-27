module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.OpticalCurvature
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.IndexComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # The Hessian of the physical radius along a true area geodesic

Both the curve and its derivative are functions of an actual real parameter.
The geodesic equation is the coordinate equation for the metric's computed
Levi-Civita symbols, not a scalar ODE for the selected test field. -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Topology ContDiff Manifold Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
open Bochner

def curvePoint (x z : ℝ→ℝ) (s : ℝ) : OrbitPlane:=(x s,z s)

def coords (a b : ℝ) : CoV:=![a,b]
def eval2 (A : Bochner.Mat) (a b : ℝ) := ∑ i,∑ j, coords a b i*coords a b j*A i j
def scalarSpeed (f : OrbitPlane→ℝ) (q : OrbitPlane) (a b : ℝ) :=
  a*orbitD 0 f q+b*orbitD 1 f q

private theorem chain_rule {x z : ℝ→ℝ} {s a b : ℝ}
    (hx : HasDerivAt x a s) (hz : HasDerivAt z b s) {f : OrbitPlane→ℝ}
    (hf : DifferentiableAt ℝ f (curvePoint x z s)) :
    HasDerivAt (fun t=>f (curvePoint x z t)) (scalarSpeed f (curvePoint x z s) a b) s := by
  have curve : HasDerivAt (curvePoint x z) (a,b) s := hx.prodMk hz
  have c:=HasFDerivAt.comp_hasDerivAt s hf.hasFDerivAt curve
  have D : fderiv ℝ f (curvePoint x z s) (a,b)=scalarSpeed f (curvePoint x z s) a b := by
    have v : ((a,b):OrbitPlane)=a • planarBasis 0+b • planarBasis 1 := by
      ext <;> simp [planarBasis]
    rw [v,map_add,map_smul,map_smul];rfl
  exact D ▸ c

/-- This is the usual geodesic acceleration in the genuine area chart. -/
def geoAcceleration (μ : ℝ) (F : Fields) (q : OrbitPlane) (a b : ℝ) (m : OrbitSlot) :=
  -eval2 (fun i j=>horizontalΓ (conformalBase μ F.k) q m i j) a b

theorem hessian_along_geodesic {μ : ℝ} {F : Fields} {x z a b : ℝ→ℝ} {s : ℝ}
    {f : OrbitPlane→ℝ} (hf : ContDiffAt ℝ 2 f (curvePoint x z s))
    (dx : HasDerivAt x (a s) s) (dz : HasDerivAt z (b s) s)
    (da : HasDerivAt a (geoAcceleration μ F (curvePoint x z s) (a s) (b s) 0) s)
    (db : HasDerivAt b (geoAcceleration μ F (curvePoint x z s) (a s) (b s) 1) s) :
    HasDerivAt (fun t=>scalarSpeed f (curvePoint x z t) (a t) (b t))
      (eval2 (fun i j=>orbitHess (conformalBase μ F.k) f i j (curvePoint x z s)) (a s) (b s)) s := by
  let q:=curvePoint x z s
  have v (j:OrbitSlot):=chain_rule dx dz ((directional_contDiffAt (n:=1) (planarBasis j) hf).differentiableAt (by norm_num))
  have p0 : HasDerivAt (fun t=>orbitD 0 f (curvePoint x z t)) (scalarSpeed (orbitD 0 f) q (a s) (b s)) s:=v 0
  have p1 : HasDerivAt (fun t=>orbitD 1 f (curvePoint x z t)) (scalarSpeed (orbitD 1 f) q (a s) (b s)) s:=v 1
  have H:=(da.mul p0).add (db.mul p1)
  convert H using 1
  · rfl
  unfold eval2 geoAcceleration scalarSpeed orbitHess
  simp only [eval2,Fin.sum_univ_two,coords,Matrix.cons_val_zero,Matrix.cons_val_one]
  dsimp only [q]
  ring

private theorem metric_eval (μ : ℝ) (F : Fields) (q : OrbitPlane) (a b : ℝ) :
    eval2 (fun i j=>conformalBase μ F.k q j i) a b=areaMetric μ F q (a,b) (a,b) := by
  simp [eval2,Fin.sum_univ_two,coords,conformalBase,CircularNative.sym2,areaMetric,areaScale]
  ring

local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

/-- Unit-speed radial Jacobi inequality, a consequence of native Einstein
and nonnegative Λ, not a radial curvature assumption. -/
theorem radial_warping_le {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ a b : ℝ} (hm : 0<μ) (hΛ : 0≤Λ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S : F.Solves μ Λ Ω) (shiftEq : F.IsShift μ shift Ω)
    (unit : areaMetric μ F (proj (c p)) (a,b) (a,b)=1) :
    let q:=proj (c p)
    eval2 (fun i j=>orbitHess (conformalBase μ F.k) (orbitRadius F) i j q) a b ≤ gaussianCurvature μ F q*orbitRadius F q := by
  let q:=proj (c p)
  have N:=P.regular.isOpen.mem_nhds P.interior
  obtain ⟨u,v⟩:=S.positive _ P.interior
  have kr : ContDiffAt ℝ 2 F.k q:=(S.Areg.contDiffAt N).add ((S.Vreg.contDiffAt N).log v.ne')
  let R:=fun i j=>horizontalRic (conformalBase μ F.k) q i j-orbitHess (conformalBase μ F.k) (orbitRadius F) i j q/orbitRadius F q
  have id (i j:OrbitSlot) := horizontal_area_Ricci hm P S (twist_of_isShift shiftEq P.interior) i j
  have QQ:= (metric_eval μ F q a b).trans unit
  have Q : eval2 R a b=2*(a*orbitD 0 (logRadius F) q+b*orbitD 1 (logRadius F) q)^2+
      (a*rotationComponent F q 0+b*rotationComponent F q 1)^2/2+2*Λ/(F.axial q)^2 := by
    rw [←mul_one (2*Λ/(F.axial q)^2),←QQ]
    unfold eval2 R
    simp only [Fin.sum_univ_two,coords,Matrix.cons_val_zero,Matrix.cons_val_one]
    dsimp only [q];rw [id,id,id,id]; ring
  have hn : 0≤eval2 R a b := by rw [Q]; positivity
  have hh : eval2 R a b=gaussianCurvature μ F q-
      eval2 (fun i j=>orbitHess (conformalBase μ F.k) (orbitRadius F) i j q) a b/orbitRadius F q := by
    conv_rhs => lhs; rw [←mul_one (gaussianCurvature μ F q),←QQ]
    unfold eval2 R
    simp only [Fin.sum_univ_two,Optical.baseRic_gaussian hm.ne' kr]
    ring
  rw [hh] at hn
  exact (div_le_iff₀ (mul_pos u v)).mp (sub_nonneg.mp hn)

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
