module

public import TruthMines.Results.ErgoregionNullLifetime.Statement
public import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalCompactness
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Time translations carry acceleration launches and preserve the actual
clock rate of their maximal geodesics. This avoids a time quotient. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ m : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric

open MGHD

def speed (τ : M → ℝ) (z : TM) : ℝ := |mvfderiv I₀ τ z.1 z.2|

include split in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem Stationary.speed_continuous : Continuous (speed (E := E) τ) := by
  have h := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ,ℝ)).continuous.comp
    (split.1.contMDiff_tangentMap (m := ∞) (by simp)).continuous
  exact h.abs

include split in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem Stationary.push (r : ℝ) (p : M) :
    mfderiv I₀ I₀ (Φ r) p (T p) = T (Φ r p) := by
  obtain ⟨_,_,iso,_,zero,act,sm,vel⟩ := split
  let γ := fun t => Φ t p
  have eq : (Φ r) ∘ γ = fun t => Φ t (Φ r p) := by
    funext t
    exact (act r t p).trans ((congrArg (fun s => Φ s p) (add_comm r t)).trans
      (act t r p).symm)
  have d : MDifferentiableAt I₀ I₀ (Φ r) (γ 0) :=
    ((iso r).1.contMDiffAt (univ_mem (α := M))).mdifferentiableAt (by simp)
  have h : (curveVelocity (I := I₀) ((Φ r) ∘ γ) 0 : E) =
      mfderiv I₀ I₀ (Φ r) (γ 0) (curveVelocity (I := I₀) γ 0) :=
    mfderiv_comp_apply _ d ((sm p 0).mdifferentiableAt (by simp)) (1 : ℝ)
  rw [eq,vel,zero] at h
  dsimp only [γ] at h
  rw [vel,zero] at h
  let F := fun x : M => (mfderiv I₀ I₀ (Φ r) x (T x) : E)
  exact (congrArg F (zero p).symm).trans h.symm

include split in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem Stationary.norm (r : ℝ) (p : M) :
    G.form (Φ r p) (T (Φ r p)) (T (Φ r p)) = G.form p (T p) (T p) := by
  rw [← split.push r p]
  exact (split.2.2.1 r).2.2 p (mem_univ _) _ _

variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))

include split met ht hT in
omit [T2Space M] in
theorem Stationary.push_acceleration (r : ℝ) (p : M) :
    mfderiv I₀ I₀ (Φ r) p (along D T T p) = along D T T (Φ r p) := by
  let e := (Φ r).toOpenPartialHomeomorph
  have h : pushField e T = T := by
    funext q
    obtain ⟨y,rfl⟩ := (Φ r).surjective q
    change pushField e T (e y) = T (e y)
    rw [pushField_apply_source T (mem_univ _)]
    exact split.push r y
  have tr := localIsometry_preserves_connection (split.2.2.1 r) D D met ht met ht
    (mem_univ p) T ((hT p).mdifferentiableAt (by simp)) (T p)
  change mfderiv I₀ I₀ (Φ r) p (along D T T p) =
    D (pushField e T) (Φ r p) (mfderiv I₀ I₀ (Φ r) p (T p)) at tr
  rw [h,split.push r p] at tr
  exact tr

include split met ht hT in
theorem Stationary.transport (r : ℝ) (p : M)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {s : ℝ} (ds : s ∈ geodesicTimeDomain D hs (launch D T p)) :
    speed (E := E) τ ((maximalGeodesicFlow D hs).flow s (launch D T (Φ r p))) =
      speed (E := E) τ ((maximalGeodesicFlow D hs).flow s (launch D T p)) := by
  let u := launch D T p
  let v := launch D T (Φ r p)
  let γ := maximalGeodesic D hs u
  let η := (Φ r) ∘ γ
  have geo := maximalGeodesic_spec D hs u
  have op := geodesicTimeDomain_open D hs u
  have mapped : IsGeodesicOn D η (geodesicTimeDomain D hs u) :=
    localIsometry_preserves_geodesic (split.2.2.1 r) D D met ht met ht op
      (fun _ _ => mem_univ _) geo.1
  have start := geodesicTimeDomain_zero D hs u
  have d : MDifferentiableAt I₀ I₀ (Φ r) (γ 0) :=
    ((split.2.2.1 r).1.contMDiffAt (univ_mem (α := M))).mdifferentiableAt (by simp)
  have chain : curveVelocity (I := I₀) η 0 =
      mfderiv I₀ I₀ (Φ r) (γ 0) (curveVelocity (I := I₀) γ 0) :=
    mfderiv_comp_apply _ d ((geo.1.1.contMDiffAt (op.mem_nhds start)).mdifferentiableAt
      (by simp)) (1 : ℝ)
  have init : tangentLift (E := E) η 0 = v := by
    have e : tangentLift (E := E) η 0 =
        tangentMap I₀ I₀ (Φ r) (tangentLift (E := E) γ 0) :=
      TotalSpace.ext rfl (heq_of_eq chain)
    rw [e,show tangentLift (E := E) γ 0 = u from maximalGeodesic_initial D hs u]
    exact TotalSpace.ext rfl (heq_of_eq (split.push_acceleration met ht hT r p))
  have eq := (maximalGeodesicFlow D hs).maximal op (geodesicTimeDomain_interval D hs u)
    start init (tangentLift_integral D mapped op)
  have s₁ := chart_curve_hasDerivAt (split.1 _) (geo.1.1.contMDiffAt (op.mem_nhds ds))
  have s₂ := chart_curve_hasDerivAt (split.1 _) (mapped.1.contMDiffAt (op.mem_nhds ds))
  have f : τ ∘ η = fun t => (τ ∘ γ) t + r := funext fun t => split.2.2.2.1 r (γ t)
  rw [f] at s₂
  rw [show (maximalGeodesicFlow D hs).flow s v = tangentLift (E := E) η s from eq.2 ds,
    ← show tangentLift (E := E) γ s = (maximalGeodesicFlow D hs).flow s u from geo.2 ds]
  exact congrArg (fun x : ℝ => |x|) (s₂.unique (s₁.add_const r))

end TruthMines.Results.ErgoregionNullLifetime
