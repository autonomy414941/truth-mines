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
open OrbitCovectors

def curvePoint (x z : ℝ→ℝ) (s : ℝ) : OrbitPlane:=(x s,z s)

def coords (a b : ℝ) : CoV:=![a,b]
def eval2 (A : OrbitCovectors.Mat) (a b : ℝ) := ∑ i,∑ j, coords a b i*coords a b j*A i j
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
theorem radial_warping_identity {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ a b : ℝ} (hm : 0<μ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S : F.Solves μ Λ Ω) (shiftEq : F.IsShift μ shift Ω)
    (unit : areaMetric μ F (proj (c p)) (a,b) (a,b)=1) :
    let q:=proj (c p)
    gaussianCurvature μ F q-
      eval2 (fun i j=>orbitHess (conformalBase μ F.k) (orbitRadius F) i j q) a b / orbitRadius F q=
      2*(a*orbitD 0 (logRadius F) q+b*orbitD 1 (logRadius F) q)^2+
      (a*rotationComponent F q 0+b*rotationComponent F q 1)^2/2+2*Λ/(F.axial q)^2 := by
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
  have hh : eval2 R a b=gaussianCurvature μ F q-
      eval2 (fun i j=>orbitHess (conformalBase μ F.k) (orbitRadius F) i j q) a b/orbitRadius F q := by
    conv_rhs => lhs; rw [←mul_one (gaussianCurvature μ F q),←QQ]
    unfold eval2 R
    simp only [Fin.sum_univ_two,Optical.baseRic_gaussian hm.ne' kr]
    ring
  exact hh.symm.trans Q

theorem radial_warping_le {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ a b : ℝ} (hm : 0<μ) (hΛ : 0≤Λ)
    (P : CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S : F.Solves μ Λ Ω) (shiftEq : F.IsShift μ shift Ω)
    (unit : areaMetric μ F (proj (c p)) (a,b) (a,b)=1) :
    let q:=proj (c p)
    eval2 (fun i j=>orbitHess (conformalBase μ F.k) (orbitRadius F) i j q) a b ≤ gaussianCurvature μ F q*orbitRadius F q := by
  obtain ⟨u,v⟩:=S.positive _ P.interior
  have Q:=radial_warping_identity hm P S shiftEq unit
  have hn:0≤gaussianCurvature μ F (proj (c p))-
      eval2 (fun i j=>orbitHess (conformalBase μ F.k) (orbitRadius F) i j (proj (c p))) a b /
        orbitRadius F (proj (c p)):=by rw [Q];positivity
  exact (div_le_iff₀ (mul_pos u v)).mp (sub_nonneg.mp hn)

/-- Along any regular unit-speed geodesic in the actual Einstein orbit chart,
the radial part of the index test has the correct sign. The unweighted
surface support is left as a separate ordinary second-variation estimate,
rather than assumed to be a smooth distance function. -/
theorem geodesic_weighted_index_bound {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {F : Fields} {shift : OrbitPlane→ℝ}
    {Ω : Set OrbitPlane} {μ Λ r : ℝ} (hm : 0<μ) (hΛ : 0≤Λ) (hr : 0<r)
    {x z a b : ℝ→ℝ} {points : ℝ→X}
    (P : ∀t∈Icc 0 r, CircularEinsteinPoint g D c (points t)
      (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (chart : ∀t∈Icc 0 r, proj (c (points t))=curvePoint x z t)
    (S : F.Solves μ Λ Ω) (shiftEq : F.IsShift μ shift Ω)
    (unit : ∀t∈Icc 0 r, areaMetric μ F (curvePoint x z t) (a t,b t) (a t,b t)=1)
    (dx : ∀t∈Icc 0 r, HasDerivAt x (a t) t) (dz : ∀t∈Icc 0 r, HasDerivAt z (b t) t)
    (da : ∀t∈Icc 0 r, HasDerivAt a (geoAcceleration μ F (curvePoint x z t) (a t) (b t) 0) t)
    (db : ∀t∈Icc 0 r, HasDerivAt b (geoAcceleration μ F (curvePoint x z t) (a t) (b t) 1) t)
    (integrable : MeasureTheory.IntegrableOn
      (fun t=>t^2*gaussianCurvature μ F (curvePoint x z t)) (Icc 0 r))
    {ordinary : ℝ} (index : ordinary ≤
      4-(2/r)*(∫ t in 0..r,t^2*gaussianCurvature μ F (curvePoint x z t))) :
    ordinary+2*r*(scalarSpeed (orbitRadius F) (curvePoint x z r) (a r) (b r) /
      orbitRadius F (curvePoint x z r))≤6 := by
  let q:=curvePoint x z
  have inside (t : ℝ) (ht : t∈Icc 0 r) : q t∈Ω := by
    change curvePoint x z t∈Ω; rw [←chart t ht]; exact (P t ht).interior
  have reg (t : ℝ) (ht : t∈Icc 0 r) : ContDiffAt ℝ 2 (orbitRadius F) (q t) := by
    have N:=(P t ht).regular.isOpen.mem_nhds (inside t ht)
    exact (S.Ureg.contDiffAt N).mul (S.Vreg.contDiffAt N)
  apply weighted_square_distance_index_bound hr
    (ρ:=fun t=>orbitRadius F (q t)) (u:=fun t=>scalarSpeed (orbitRadius F) (q t) (a t) (b t))
    (v:=fun t=>eval2 (fun i j=>orbitHess (conformalBase μ F.k) (orbitRadius F) i j (q t)) (a t) (b t))
    (K:=fun t=>gaussianCurvature μ F (q t))
  · intro t ht; exact chain_rule (dx t ht) (dz t ht) ((reg t ht).differentiableAt (by norm_num))
  · intro t ht; exact hessian_along_geodesic (reg t ht) (dx t ht) (dz t ht) (da t ht) (db t ht)
  · intro t ht; obtain ⟨U,V⟩:=S.positive _ (inside t ht); exact mul_pos U V
  · intro t ht
    have h:=radial_warping_le hm hΛ (P t ht) S shiftEq (a:=a t) (b:=b t)
    simpa only [chart t ht] using h (by rw [chart t ht];exact unit t ht)
  · exact integrable
  · exact index

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
