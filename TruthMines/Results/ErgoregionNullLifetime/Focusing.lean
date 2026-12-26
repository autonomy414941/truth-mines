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
variable (met : g.Compatible D) (ht : D.torsion = 0) (hT : CMDiff ∞ (T% T))
  (hk : g.IsIntrinsicKillingOn T univ) (sheet : NullSheet g D hs T N S)
  (lower : ∀ p ∈ S, m ≤ g.form p (T p) (T p))

include met ht hT hk sheet lower in
theorem boost_identity (hp : p ∈ minima g T S m)
    {b : Module.Basis (Fin 4) ℝ (TangentSpace I₀ p)} (frame : Adapted g p (N p) (T p) b)
    {a : ℝ} (ha : D T p (N p) = a • N p) :
    ricciTensor D hs ht p (T p) (T p) =
      2 * (g.form p (D (along D T T) p (N p)) (b 1) - a^2) +
      g.form p (D (along D T T) p (b 3)) (b 3) := by
  have ne : g.form p (N p) (b 3) = 0 := by rw [← frame.1,frame.pair]; rfl
  have nn : g.form p (N p) (b 1) = 1 := by rw [← frame.1,frame.pair]; rfl
  have he : g.form p (D T p (T p)) (b 3) = 0 :=
    (minimum_test met ht hT hk sheet lower hp (b 3) ne).1
  have ae : D T p (b 3) = g.form p (D T p (b 3)) (b 1) • N p := by
    apply frame.normal
    · exact differentiated_tangency met hT sheet hp.1 _ ne
    · linarith only [he,skew met ht hk (b 3) (T p)]
    · linarith only [skew met ht hk (b 3) (b 3)]
  have ksq : g.form p (D T p (D T p (N p))) (b 1) = a^2 := by
    rw [ha,map_smul,ha]
    simp only [map_smul,smul_apply,smul_eq_mul,nn]
    ring
  have esq : g.form p (D T p (D T p (b 3))) (b 3) = 0 := by
    rw [ae,map_smul,ha]
    simp only [map_smul,smul_apply,ne,smul_zero]
  rw [ricci_trace met frame hs ht,acceleration_curvature met hs ht hT hk,
    acceleration_curvature met hs ht hT hk]
  simp only [map_sub,sub_apply,ksq,esq,sub_zero]

include met ht hT hk sheet lower in
theorem growth_rate (ein : ∀ x, ricciTensor D hs ht x = Λ • g.form x)
    (hp : p ∈ minima g T S m) {v : TangentSpace I₀ p} (nz : v ≠ 0)
    (dir : ∃ r : ℝ, v = r • N p) {u : ℝ}
    (du : D (along D T T) p v = u • v) : Λ * m / 2 ≤ u := by
  obtain ⟨r,rfl⟩ := dir
  have nr : r ≠ 0 := fun h => nz (by rw [h,zero_smul])
  obtain ⟨b,frame⟩ := (sheet p hp.1).2.1
  obtain ⟨a,ha⟩ := generator_eigen met ht hT hk sheet hp.1
  have j := boost_identity met ht hT hk sheet lower hp frame ha
  have nn : g.form p (N p) (b 1) = 1 := by rw [← frame.1,frame.pair]; rfl
  have test := congrArg (fun w => g.form p w (b 1)) du
  simp only [map_smul,smul_apply,smul_eq_mul,nn,mul_one] at test
  have coeff : g.form p (D (along D T T) p (N p)) (b 1) = u :=
    mul_left_cancel₀ nr (test.trans (mul_comm _ _))
  rw [ein p,smul_apply,smul_apply,smul_eq_mul,hp.2,coeff] at j
  have ne : g.form p (N p) (b 3) = 0 := by rw [← frame.1,frame.pair]; rfl
  linarith only [j,sq_nonneg a,(minimum_test met ht hT hk sheet lower hp _ ne).2]

include met ht hT hk sheet in
theorem generator_minimum (hp : p ∈ minima g T S m) (r : ℝ) :
    let u := TotalSpace.mk' E p (r • N p)
    let γ := maximalGeodesic D hs u
    ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ minima g T S m ∧
      ∃ a : ℝ, curveVelocity (I := I₀) γ s = a • N (γ s) := by
  let u := TotalSpace.mk' E p (r • N p)
  let γ := maximalGeodesic D hs u
  let f := fun s => g.form (γ s) (T (γ s)) (T (γ s))
  have init : γ 0 = p := congrArg (fun z : TM => z.1) (maximalGeodesic_initial D hs u)
  have z : f 0 = m := by dsimp only [f]; rw [init,hp.2]
  obtain ⟨b,frame⟩ := (sheet p hp.1).2.1
  have null : g.form p (N p) (r • N p) = 0 := by
    rw [map_smul,← frame.1,frame.pair]; exact smul_zero _
  have stay := ((sheet p hp.1).2.2.1 _ null).2
  have op := geodesicTimeDomain_open D hs u
  have dom := op.mem_nhds (geodesicTimeDomain_zero D hs u)
  have geo := maximalGeodesic_spec D hs u
  have localData : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S ∧
      (∃ a : ℝ, curveVelocity (I := I₀) γ t = a • N (γ t)) ∧ HasDerivAt f 0 t := by
    filter_upwards [stay,(sheet p hp.1).2.2.2 r,dom] with t st dir dt
    have vel : ∃ a : ℝ, curveVelocity (I := I₀) γ t = a • N (γ t) := by
      change (fun w : TM => ∃ a : ℝ, w.2 = a • N w.1) (tangentLift (E := E) γ t)
      rw [show tangentLift (E := E) γ t = _ from geo.2 dt]
      exact dir
    refine ⟨st,vel,?_⟩
    have d := norm_rate met ht hT hk (geo.1.1.contMDiffAt (op.mem_nhds dt))
    obtain ⟨a,ha⟩ := vel
    obtain ⟨l,hl⟩ := generator_eigen met ht hT hk sheet st
    have orth := skew met ht hk (T (γ t)) (N (γ t))
    rw [hl,map_smul,smul_apply,g.symmetric _ (N _) (T _),tangency sheet st,
      smul_zero,add_zero] at orth
    change HasDerivAt f (-2 * g.form (γ t) (D T (γ t) (T (γ t)))
      (curveVelocity (I := I₀) γ t)) t at d
    rwa [ha,map_smul,orth,smul_zero,mul_zero] at d
  obtain ⟨l,b,hi,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp localData
  filter_upwards [isOpen_Ioo.mem_nhds hi] with t ht'
  have eq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ h => (sub h).2.2.differentiableAt.differentiableWithinAt)
    (fun _ h => (sub h).2.2.deriv) ht' hi
  exact ⟨⟨(sub ht').1,eq.trans z⟩,(sub ht').2.1⟩

end TruthMines.Results.ErgoregionNullLifetime
