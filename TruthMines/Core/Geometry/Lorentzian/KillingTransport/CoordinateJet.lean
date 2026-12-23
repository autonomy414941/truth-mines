module

public import TruthMines.Core.Geometry.Lorentzian.KillingTransport.Prolongation
public import TruthMines.Core.Geometry.Lorentzian.ConnectionCoefficients
public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence
import Mathlib.Tactic.Module

/-! # The determined Killing jet system in a real manifold chart -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.KillingTransport
open CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (c : OpenPartialHomeomorph M E) (b : Module.Basis ι ℝ E)

def frame (i : ι) : Field := AtlasChart.field c (b i)

def linearCoeff (i : ι) (p : M) : TangentSpace I₀ p →ₗ[ℝ] ℝ :=
  (b.coord i).comp (mfderiv I₀ I₀ c p).toLinearMap

def coeff (Y : Field) (i : ι) (p : M) : ℝ := linearCoeff c b i p (Y p)

omit [Fintype ι] [DecidableEq ι] in
theorem frame_smooth (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (i : ι) : CMDiff[c.source] ∞ (T% (frame c b i)) :=
  fun _q hq => (AtlasChart.field_smooth c hc (b i) hq).contMDiffWithinAt

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_smooth (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (Y : Field) {p : M} (hp : p ∈ c.source)
    (hY : CMDiffAt ∞ (T% Y) p) (i : ι) : CMDiffAt ∞ (coeff c b Y i) p := by
  have h := AtlasConnection.coordinateVelocity_smooth c hc hp Y hY
  exact ((b.coord i).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp p h)

omit [Fintype ι] in
theorem coeff_frame (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (i j : ι) {p : M} (hp : p ∈ c.source) :
    linearCoeff c b i p (frame c b j p) = if j = i then 1 else 0 := by
  change b.coord i (mfderiv I₀ I₀ c p (AtlasChart.field c (b j) p)) = _
  rw [AtlasChart.push_field c hc _ hp]
  simp [Finsupp.single_apply]

omit [DecidableEq ι] in
/-- Genuine chart expansion of an arbitrary tangent section in the chosen
model basis pulled back through the actual chart differential. -/
theorem sum_coeff (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (Y : Field) {p : M} (hp : p ∈ c.source) :
    Y p = ∑ i, coeff c b Y i p • frame c b i p := by
  obtain ⟨L,hL⟩ := AtlasChart.deriv_invertible c hc hp
  apply L.injective
  change L.toContinuousLinearMap (Y p) = L.toContinuousLinearMap (∑ i, coeff c b Y i p • frame c b i p)
  rw [hL]
  have push (i : ι) : mfderiv I₀ I₀ c p (frame c b i p) = b i :=
    AtlasChart.push_field c hc _ hp
  simp only [map_sum, map_smul, push]
  change mfderiv I₀ I₀ c p (Y p) = ∑ i, b.coord i (mfderiv I₀ I₀ c p (Y p)) • b i
  simpa only [Module.Basis.coord_apply] using (b.sum_repr (mfderiv I₀ I₀ c p (Y p))).symm

theorem coeff_rate (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (D : Conn) (Y : Field) {p : M} (hp : p ∈ c.source)
    (hY : CMDiffAt ∞ (T% Y) p) (i : ι) (v : TangentSpace I₀ p) :
    mvfderiv I₀ (coeff c b Y i) p v =
      linearCoeff c b i p (D Y p v) -
        ∑ j, coeff c b Y j p * linearCoeff c b i p (D (frame c b j) p v) := by
  have he : Y =ᶠ[𝓝 p] fun q => ∑ j, coeff c b Y j q • frame c b j q := by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    exact sum_coeff c b hc Y hq
  have h := ConnectionCoefficients.differentiate_coefficients D v Y (frame c b) (coeff c b Y)
    (hY.mdifferentiableAt (by simp))
    (fun j => AtlasChart.field_mdifferentiable c hc (b j) hp)
    (fun j => (coeff_smooth c b hc Y hp hY j).mdifferentiableAt (by simp)) he
  have eq := congrArg (linearCoeff c b i p) h
  simp only [map_sum,map_add,map_smul,smul_eq_mul,Finset.sum_add_distrib,
    coeff_frame c b hc _ _ hp, mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at eq
  linarith

def curvatureCoeff (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (i j m k : ι) : M → ℝ :=
  coeff c b (riemannOnFields D hreg ht (frame c b k) (frame c b m) (frame c b j)) i

def firstJetCoeff (D : Conn) (K : Field) (i j : ι) : M → ℝ :=
  coeff c b (along D (frame c b j) K) i

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem along_smooth (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (X Y : Field) (hX : CMDiff[c.source] ∞ (T% X)) (hY : CMDiff[c.source] ∞ (T% Y)) :
    CMDiff[c.source] ∞ (T% (along D X Y)) :=
  ((hreg c.source c.open_source).contMDiff (σ := Y) hY).clm_bundle_apply hX

omit [DecidableEq ι] in
theorem connectionCoefficient_smooth (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {p : M} (hp : p ∈ c.source) (i j k : ι) :
    CMDiffAt ∞ (fun q => AtlasChart.connectionCoefficient b c D q i k j) p :=
  coeff_smooth c b hc _ hp
    ((along_smooth c D hreg _ _ (frame_smooth c b hc k) (frame_smooth c b hc j)).contMDiffAt
      (c.open_source.mem_nhds hp)) i

theorem curvatureCoeff_smooth (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) {p : M} (hp : p ∈ c.source) (i j m k : ι) :
    CMDiffAt ∞ (curvatureCoeff c b D hreg ht i j m k) p :=
  coeff_smooth c b hc _ hp
    ((riemannOnFields_contMDiffOn D hreg ht c.open_source _ _ _
      (frame_smooth c b hc k) (frame_smooth c b hc m) (frame_smooth c b hc j)).contMDiffAt
      (c.open_source.mem_nhds hp)) i

theorem firstJetCoeff_smooth (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (K : Field) (hK : CMDiff[c.source] ∞ (T% K))
    {p : M} (hp : p ∈ c.source) (i j : ι) :
    CMDiffAt ∞ (firstJetCoeff c b D K i j) p :=
  coeff_smooth c b hc _ hp
    ((along_smooth c D hreg _ _ (frame_smooth c b hc j) hK).contMDiffAt
      (c.open_source.mem_nhds hp)) i

/-- The first half of the Killing jet system, from the definition of
the covariant derivative in actual chart components. -/
theorem value_component_rate (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (D : Conn) (K : Field)
    {p : M} (hp : p ∈ c.source) (hK : CMDiffAt ∞ (T% K) p) (i k : ι) :
    mvfderiv I₀ (coeff c b K i) p (frame c b k p) =
      firstJetCoeff c b D K i k p -
        ∑ j, coeff c b K j p * AtlasChart.connectionCoefficient b c D p i k j := by
  exact coeff_rate c b hc D K hp hK i (frame c b k p)

/-- The second half follows from the intrinsic Killing transport law.
It is a homogeneous linear system in the actual value and first jet,
with coefficients supplied entirely by the connection and curvature. -/
theorem derivative_component_rate (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (K : Field) (hK : CMDiff[c.source] ∞ (T% K)) (hk : g.IsIntrinsicKillingOn K c.source)
    {p : M} (hp : p ∈ c.source) (i j k : ι) :
    mvfderiv I₀ (firstJetCoeff c b D K i j) p (frame c b k p) =
      (∑ m, AtlasChart.connectionCoefficient b c D p m k j * firstJetCoeff c b D K i m p) +
      (∑ m, coeff c b K m p * curvatureCoeff c b D hreg ht i j m k p) -
      (∑ m, firstJetCoeff c b D K m j p * AtlasChart.connectionCoefficient b c D p i k m) := by
  let S := frame c b
  let Y := along D (S j) K
  have dY := (along_smooth c D hreg _ _ (frame_smooth c b hc j) hK).contMDiffAt
    (c.open_source.mem_nhds hp)
  have h := coeff_rate c b hc D Y hp dY i (S k p)
  change mvfderiv I₀ (firstJetCoeff c b D K i j) p (S k p) =
      linearCoeff c b i p (D Y p (S k p)) -
        ∑ m, firstJetCoeff c b D K m j p * AtlasChart.connectionCoefficient b c D p i k m at h
  rw [h]
  have sec := killing_second_covariant_derivative g D hreg hg ht K (S k) (S j)
    c.open_source hp hK hk (frame_smooth c b hc k) (frame_smooth c b hc j)
  let R := curvatureTensor D hreg ht p
  change D Y p (S k p) - D K p (D (S j) p (S k p)) =
      R (S k p) (K p) (S j p) at sec
  have e : D Y p (S k p) = D K p (D (S j) p (S k p)) + R (S k p) (K p) (S j p) := by
    rw [sub_eq_iff_eq_add] at sec
    simpa [add_comm] using sec
  rw [e,map_add]
  have hΓ : D (S j) p (S k p) = ∑ m, AtlasChart.connectionCoefficient b c D p m k j • S m p :=
    sum_coeff c b hc (along D (S k) (S j)) hp
  have hval : K p = ∑ m, coeff c b K m p • S m p := sum_coeff c b hc K hp
  rw [hΓ, hval]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  rfl

end TruthMines.Core.Geometry.Lorentzian.KillingTransport
