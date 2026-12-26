module

public import TruthMines.Results.ErgoregionNullLifetime.Minimum

/-! The stationary minimum stays on a null generator, and the Killing acceleration
grows there. The boost term has a favorable sign, even at a zero of the acceleration. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
variable {k : TangentSpace 𝓘(ℝ,E) p} (met : g.Compatible D) (ht : D.torsion = 0)
  (hT : CMDiff ∞ (T% T)) (hk : g.IsIntrinsicKillingOn T univ)
  (leaf : NullLeaf g D hs T N S) (lower : ∀ p ∈ closure S, m ≤ g.form p (T p) (T p))

-- In the (k,n,T,e) frame the trace on the two null slots gives a factor
-- of two. The square of ∇T has a boost contribution there and none in e.
include met ht hT hk leaf lower in
theorem boost_identity (hp : p ∈ minima g T S m)
    (inc : Incident N S p k) (nk : k ≠ 0)
    {b : Module.Basis (Fin 4) ℝ (TangentSpace I₀ p)} (frame : Adapted g p k (T p) b)
    {a : ℝ} (ha : D T p k = a • k) :
    ricciTensor D hs ht p (T p) (T p) =
      2 * (g.form p (D (along D T T) p k) (b 1) - a^2) +
      g.form p (D (along D T T) p (b 3)) (b 3) := by
  have ne : g.form p k (b 3) = 0 := by rw [← frame.1,frame.pair]; rfl
  have nn : g.form p k (b 1) = 1 := by rw [← frame.1,frame.pair]; rfl
  have he : g.form p (D T p (T p)) (b 3) = 0 :=
    (minimum_test met ht hT hk leaf lower hp inc nk (b 3) ne).1
  have ae : D T p (b 3) = g.form p (D T p (b 3)) (b 1) • k := by
    apply frame.normal
    · exact inc.derivative met hT leaf _ ne
    · linarith only [he,skew met ht hk (b 3) (T p)]
    · linarith only [skew met ht hk (b 3) (b 3)]
  have ksq : g.form p (D T p (D T p k)) (b 1) = a^2 := by
    rw [ha,map_smul,ha]
    simp only [map_smul,smul_apply,smul_eq_mul,nn]
    ring
  have esq : g.form p (D T p (D T p (b 3))) (b 3) = 0 := by
    rw [ae,map_smul,ha]
    simp only [map_smul,smul_apply,ne,smul_zero]
  rw [ricci_trace met frame hs ht,acceleration_curvature met hs ht hT hk,
    acceleration_curvature met hs ht hT hk]
  simp only [map_sub,sub_apply,ksq,esq,sub_zero]

include met ht hT hk leaf lower in
theorem boost_bound (ein : ∀ x, ricciTensor D hs ht x = Λ • g.form x)
    (hp : p ∈ minima g T S m)
    (inc : Incident N S p k) (nk : k ≠ 0)
    {b : Module.Basis (Fin 4) ℝ (TangentSpace I₀ p)} (frame : Adapted g p k (T p) b) :
    Λ * m / 2 ≤ g.form p (D (along D T T) p k) (b 1) := by
  obtain ⟨a,ha⟩ := inc.eigen met ht hT hk leaf nk
  have j := boost_identity met ht hT hk leaf lower hp inc nk frame ha
  rw [ein p,smul_apply,smul_apply,smul_eq_mul,hp.2] at j
  have ne : g.form p k (b 3) = 0 := by rw [← frame.1,frame.pair]; rfl
  linarith only [j,sq_nonneg a,(minimum_test met ht hT hk leaf lower hp inc nk _ ne).2]

include met ht hT hk leaf in
theorem generator_minimum (hp : p ∈ minima g T S m) (inc : Incident N S p k) :
    let u := TotalSpace.mk' E p k
    let γ := maximalGeodesic D hs u
    ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ minima g T S m ∧
      Incident N S (γ s) (curveVelocity (I := I₀) γ s) := by
  let u := TotalSpace.mk' E p k
  let γ := maximalGeodesic D hs u
  let f := fun s => g.form (γ s) (T (γ s)) (T (γ s))
  have init : γ 0 = p := congrArg (fun z : TM => z.1) (maximalGeodesic_initial D hs u)
  have z : f 0 = m := by dsimp only [f]; rw [init,hp.2]
  have op := geodesicTimeDomain_open D hs u
  have geo := maximalGeodesic_spec D hs u
  have localData : ∀ᶠ t in 𝓝 (0 : ℝ), Incident N S (γ t) (curveVelocity (I := I₀) γ t) ∧
      HasDerivAt f 0 t := by
    filter_upwards [op.mem_nhds (geodesicTimeDomain_zero D hs u)] with t dt
    have vel : Incident N S (γ t) (curveVelocity (I := I₀) γ t) := by
      change (fun w : TM => Incident N S w.1 w.2) (tangentLift (E := E) γ t)
      rw [show tangentLift (E := E) γ t = _ from geo.2 dt]
      exact inc.flow leaf dt
    refine ⟨vel,?_⟩
    have d := norm_rate met ht hT hk (geo.1.1.contMDiffAt (op.mem_nhds dt))
    have orth := vel.derivative met hT leaf _ (vel.orth hT leaf)
    change HasDerivAt f (-2 * g.form (γ t) (D T (γ t) (T (γ t)))
      (curveVelocity (I := I₀) γ t)) t at d
    rwa [orth,mul_zero] at d
  obtain ⟨l,b,hi,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp localData
  filter_upwards [isOpen_Ioo.mem_nhds hi] with t ht'
  have eq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ h => (sub h).2.differentiableAt.differentiableWithinAt)
    (fun _ h => (sub h).2.deriv) ht' hi
  exact ⟨⟨(sub ht').1.base,eq.trans z⟩,(sub ht').1⟩

end TruthMines.Results.ErgoregionNullLifetime
