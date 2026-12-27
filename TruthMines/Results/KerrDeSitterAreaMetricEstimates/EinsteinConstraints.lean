module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.OrbitGramShape
import Mathlib.Tactic

/-! # Horizontal Einstein constraints from the native Ricci tensor -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Manifold Topology ContDiff Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

def orbitHess (Q : OrbitPlane→OrbitMatrix) (f : OrbitPlane→ℝ) (i j : OrbitSlot) (y : OrbitPlane) :=
  orbitD i (orbitD j f) y - ∑ b, horizontalΓ Q y b i j * orbitD b f y

theorem orbitD_ratio_rate {f : OrbitPlane→ℝ} {y : OrbitPlane} (df : ContDiffAt ℝ 2 f y)
    (hn : f y≠0) (i j : OrbitSlot) :
    orbitD i (fun x=>orbitD j f x/f x) y =
      orbitD i (orbitD j f) y / f y - orbitD j f y*orbitD i f y / (f y)^2 := by
  let b:=planarBasis i
  have h : DifferentiableAt ℝ (orbitD j f) y :=
    (directional_contDiffAt (n:=1) (planarBasis j) df).differentiableAt (by norm_num)
  have d:=df.differentiableAt (by norm_num)
  have H := directional_mul_real b (a:=orbitD j f) (b:=fun x=>(f x)⁻¹) h (d.inv hn)
  have H' := dir_chain (v:=b) d (hasDerivAt_inv hn)
  change directional b (fun x=>orbitD j f x/f x) y=_
  simp_rw [div_eq_mul_inv]
  rw [H,H']
  change _=directional b (orbitD j f) y * _-orbitD j f y*directional b f y*_
  field_simp [hn]; ring

/-- Coordinate-invariant horizontal curvature evaluated on the adapted
orbit basis. The angular-shift contribution has the positive sign because
the cyclic block has Lorentzian signature. -/
theorem native_horizontal_lapse_axial (g : PseudoRiemannianMetric I₀ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hm : g.Compatible D) (ht : D.torsion=0)
    (hr : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn SpacetimeModel ∞ D.toFun U)
    (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c∈IsManifold.maximalAtlas I₀ ∞ X)
    {Q : OrbitPlane→OrbitMatrix} {U V shift : OrbitPlane→ℝ} {Ω : Set OrbitPlane}
    (reg : RegularBlocks Q (lapseAxialGram U V shift) Ω)
    (dU : ContDiffOn ℝ 2 U Ω) (dV : ContDiffOn ℝ 2 V Ω) (dshift : DifferentiableOn ℝ shift Ω)
    (hn : ∀ y∈Ω, U y≠0 ∧ V y≠0)
    {p : X} (hp : p∈c.source) (hy : proj (c p)∈Ω)
    (hrep : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative Q (lapseAxialGram U V shift))
    (hd : ∀ a i j, DifferentiableAt ℝ (fun y=>orbitBlockChristoffel Q (lapseAxialGram U V shift) y a i j) (proj (c p)))
    (i j : OrbitSlot) :
    let y:=proj (c p)
    CurvatureOperator.ricciTensor D hr ht p (coordinateField c (.inl j) p) (coordinateField c (.inl i) p) =
      horizontalRic Q y i j-orbitHess Q U i j y/U y-orbitHess Q V i j y/V y+
        (V y)^2*orbitD i shift y*orbitD j shift y/(2*(U y)^2) := by
  let y:=proj (c p)
  let G:=lapseAxialGram U V shift
  let S:=cyclicShape G
  let B:=horizontalΓ Q y
  have DU:=dU.contDiffAt (reg.isOpen.mem_nhds hy)
  have DV:=dV.contDiffAt (reg.isOpen.mem_nhds hy)
  have DZ:=dshift.differentiableAt (reg.isOpen.mem_nhds hy)
  have T (m:OrbitSlot) {x:OrbitPlane} (hx:x∈Ω) :
      (∑ a, S x a m a)=orbitD m U x/U x+orbitD m V x/V x :=
    lapseAxial_shape_trace ((dU.contDiffAt (reg.isOpen.mem_nhds hx)).differentiableAt (by norm_num))
      ((dV.contDiffAt (reg.isOpen.mem_nhds hx)).differentiableAt (by norm_num))
      (dshift.differentiableAt (reg.isOpen.mem_nhds hx)) (hn x hx).1 (hn x hx).2 m
  have dS (a:OrbitSlot) : DifferentiableAt ℝ (fun x=>S x a j a) y := hd (.inr a) (.inl j) (.inr a)
  have r (f:OrbitPlane→ℝ) (hf:ContDiffAt ℝ 2 f y) (hv:f y≠0) :
      DifferentiableAt ℝ (fun x=>orbitD j f x/f x) y := by
    have df : DifferentiableAt ℝ (orbitD j f) y :=
      (directional_contDiffAt (n:=1) (planarBasis j) hf).differentiableAt (by norm_num)
    simp only [div_eq_mul_inv]
    exact df.mul ((hf.differentiableAt (by norm_num)).inv hv)
  obtain ⟨u,v⟩:=hn _ hy
  have Gm : (fun x=>∑ a, S x a j a) =ᶠ[𝓝 y] fun x=>orbitD j U x/U x+orbitD j V x/V x := by
    filter_upwards [reg.isOpen.mem_nhds hy] with x hx
    exact T j hx
  have DT : (∑ a,orbitD i (fun x=>S x a j a) y)=
      orbitD i (fun x=>orbitD j U x/U x) y+orbitD i (fun x=>orbitD j V x/V x) y := by
    have dSum := directional_add_real (planarBasis i) (dS 0) (dS 1)
    have dSum' := directional_add_real (planarBasis i) (r U DU u) (r V DV v)
    rw [Fin.sum_univ_two]
    change directional (planarBasis i) _ y+directional (planarBasis i) _ y=_
    rw [←dSum]
    calc _=directional (planarBasis i) (fun x=>orbitD j U x/U x+orbitD j V x/V x) y := by
           apply directional_congr; simpa only [Fin.sum_univ_two] using Gm
         _=_ := dSum'
  have total : (∑ a, (-orbitD i (fun x=>S x a j a) y+
      ∑ b,(B b i j*S y a b a-S y b j a*S y a i b)))=
      -(∑a,orbitD i (fun x=>S x a j a) y)+(∑ b,B b i j*(∑a,S y a b a))-
        (∑a,∑b,S y b j a*S y a i b) := by simp [Fin.sum_univ_two]; ring
  have P:=lapseAxial_shape_pair (DU.differentiableAt (by norm_num)) (DV.differentiableAt (by norm_num)) DZ u v i j
  dsimp only
  rw [horizontalRicci_split g D hm ht hr c hc reg hp hy hrep hd]
  change horizontalRic Q y i j+_=_
  have trB : (∑ b,B b i j*(∑ a,S y a b a)) =
      ∑ b,B b i j*(orbitD b U y/U y+orbitD b V y/V y) := by
    apply Finset.sum_congr rfl
    intro b _; rw [T b hy]
  rw [total,DT,orbitD_ratio_rate DU u,orbitD_ratio_rate DV v,trB,P]
  simp only [orbitHess,Fin.sum_univ_two]
  dsimp only [B]
  ring

/-- Full native Einstein and twist data at a point in an open circular chart.
The twist equation identifies the differential of the angular shift rather
than postulating any second-order horizontal Ricci or Hessian formula. -/
structure CircularEinsteinPoint (g : PseudoRiemannianMetric I₀ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (c : OpenPartialHomeomorph X SpacetimeModel) (p : X) (Q : OrbitPlane→OrbitMatrix)
    (U V shift : OrbitPlane→ℝ) (Ω : Set OrbitPlane) (Λ : ℝ) where
  compatible : g.Compatible D
  torsion : D.torsion=0
  smooth : ∀ W : Set X, IsOpen W → ContMDiffCovariantDerivativeOn SpacetimeModel ∞ D.toFun W
  atlas : c∈IsManifold.maximalAtlas I₀ ∞ X
  regular : RegularBlocks Q (lapseAxialGram U V shift) Ω
  lapse : ContDiffOn ℝ 2 U Ω
  axial : ContDiffOn ℝ 2 V Ω
  angular : DifferentiableOn ℝ shift Ω
  nonzero : ∀ y∈Ω, U y≠0 ∧ V y≠0
  source : p∈c.source
  interior : proj (c p)∈Ω
  represents : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative Q (lapseAxialGram U V shift)
  christoffel : ∀ a i j, DifferentiableAt ℝ
    (fun y=>orbitBlockChristoffel Q (lapseAxialGram U V shift) y a i j) (proj (c p))
  einstein : ∀ v w : TangentSpace I₀ p, CurvatureOperator.ricciTensor D smooth torsion p v w =
    Λ * g.form p v w

/-- Components of the inverse Hodge rotation of the twist in the oriented
chart with base conformal to μ² dx² + dy² and shift convention dφ−ω dt. -/
def starRotation (μ : ℝ) (V Y : OrbitPlane→ℝ) (y : OrbitPlane) (i : OrbitSlot) : ℝ :=
  if i=0 then μ*orbitD 1 Y y/(V y)^2 else -orbitD 0 Y y/(μ*(V y)^2)

/-- The oriented inverse twist is exactly the shift relation already used for
the native four-metric. This comparison is before squaring either component. -/
theorem twist_of_isShift {F : Fields} {μ : ℝ} {Ω : Set OrbitPlane}
    {shift : OrbitPlane→ℝ} (h : F.IsShift μ shift Ω) {p : OrbitPlane} (hp : p∈Ω)
    (i : OrbitSlot) : orbitD i shift p =
      F.lapse p / F.axial p * starRotation μ F.axial F.twist p i := by
  have d := (h p hp).fderiv
  change fderiv ℝ shift p (planarBasis i) = _
  rw [d]
  fin_cases i <;>
    simp [TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.VacuumFields.dragForm,
      starRotation, orbitD, directional, planarBasis, dxConformal, dyConformal, Prolate.directions, Prolate.radial, Prolate.polar, div_eq_mul_inv,
      mul_inv_rev] <;> ring

/-- R2. Einstein's horizontal equations give a genuine tensor identity,
even at nonzero rotation. -/
theorem horizontalEinstein_constraint {g : PseudoRiemannianMetric I₀ X}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _)}
    {c : OpenPartialHomeomorph X SpacetimeModel} {p : X} {Q : OrbitPlane→OrbitMatrix}
    {U V shift Y : OrbitPlane→ℝ} {Ω : Set OrbitPlane} {Λ μ : ℝ}
    (P : CircularEinsteinPoint g D c p Q U V shift Ω Λ)
    (twist : ∀ i, orbitD i shift (proj (c p)) =
      U (proj (c p))/V (proj (c p))*starRotation μ V Y (proj (c p)) i) (i j : OrbitSlot) :
    let y:=proj (c p)
    horizontalRic Q y i j-orbitHess Q U i j y/U y-orbitHess Q V i j y/V y =
      Λ*Q y j i-(1/2:ℝ)*starRotation μ V Y y i*starRotation μ V Y y j := by
  let y:=proj (c p)
  have eq:=native_horizontal_lapse_axial g D P.compatible P.torsion P.smooth c P.atlas P.regular
    P.lapse P.axial P.angular P.nonzero P.source P.interior P.represents P.christoffel i j
  have sym:=congrArg (fun M : Matrix CircularSlot CircularSlot ℝ => M (.inl j) (.inl i))
    P.represents.self_of_nhds
  have base : g.form p (coordinateField c (.inl j) p) (coordinateField c (.inl i) p)=Q y j i := by
    change g.form (c.symm (c p)) (coordinateField c (.inl j) (c.symm (c p)))
      (coordinateField c (.inl i) (c.symm (c p)))=Q y j i at sym
    rw [c.left_inv P.source] at sym
    exact sym
  dsimp only at eq ⊢
  rw [P.einstein,base,twist i,twist j] at eq
  obtain ⟨u,v⟩:=P.nonzero _ P.interior
  change U y≠0 at u
  change V y≠0 at v
  have ratio : V y^2*(U y/V y*starRotation μ V Y y i)*(U y/V y*starRotation μ V Y y j)/(2*U y^2) =
      (1/2:ℝ)*starRotation μ V Y y i*starRotation μ V Y y j := by field_simp [u,v]
  rw [ratio] at eq
  linarith only [eq]

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
