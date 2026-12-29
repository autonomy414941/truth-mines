module

public import TruthMines.Results.ErgoregionNullLifetime.Rates

/-! Recover the differentiable scalar multiplier of a parallel velocity locally.
Test against smooth ambient sections so that no global dual null normal is needed. -/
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

open Jacobi
variable {γ : ℝ → M} {t : ℝ} {J : Set ℝ}
  (met : g.Compatible D) (geo : IsGeodesicOn D γ J) (op : IsOpen J)
local notation "V" => curveVelocity (I := I₀) γ

include met geo op in
omit [T2Space M] in
private theorem test_velocity (ht : t ∈ J) (Z : Field) (hZ : CMDiffAt ∞ (T% Z) (γ t)) :
    HasDerivAt (fun s => g.form (γ s) (V s) (Z (γ s)))
      (g.form (γ t) (V t) (D Z (γ t) (V t))) t := by
  have hg := geo.1.contMDiffAt (op.mem_nhds ht)
  have d := metric_along_deriv g D met hg (W := fun s => Z (γ s))
    (velocity_smooth hg) (hZ.comp t hg)
  rw [section_rate D Z hg hZ,alongRate_geodesic_velocity_zero D geo op ht,
    map_zero,zero_apply,zero_add] at d
  exact d

include met geo op in
omit [T2Space M] in
private theorem rate_factor (ht : t ∈ J) (Y : Field) (hY : CMDiff ∞ (T% Y))
    {b : ℝ → ℝ} (db : DifferentiableAt ℝ b t)
    (mul : ∀ᶠ s in 𝓝 t, Y (γ s) = b s • V s) :
    D Y (γ t) (V t) = deriv b t • V t := by
  apply g.eq_of_form_eq
  intro w
  let Z := extend E w
  obtain ⟨s,hs,sm⟩ := exists_contMDiffOn_extend (k := ∞) I₀ E w
  have hZ : CMDiffAt ∞ (T% Z) (γ t) := sm.contMDiffAt hs
  have d1 := pairing_rate met (geo.1.contMDiffAt (op.mem_nhds ht)) (hY _) hZ
  have d2 := db.hasDerivAt.mul (test_velocity met geo op ht Z hZ)
  have eq : (fun r => g.form (γ r) (Y (γ r)) (Z (γ r))) =ᶠ[𝓝 t]
      fun r => b r * g.form (γ r) (V r) (Z (γ r)) := by
    filter_upwards [mul] with r hr
    rw [hr,map_smul,smul_apply,smul_eq_mul]
  have h := d1.unique (d2.congr_of_eventuallyEq eq)
  rw [mul.self_of_nhds,map_smul,smul_apply,smul_eq_mul] at h
  have hz : Z (γ t) = w := extend_apply_self _ _
  rw [hz] at h
  rw [map_smul,smul_apply,smul_eq_mul]
  linarith only [h]

include met geo op in
omit [T2Space M] in
theorem scalar_factor (h0 : 0 ∈ J) (Y : Field) (hY : CMDiff ∞ (T% Y)) (nz : V 0 ≠ 0)
    (line : ∀ᶠ t in 𝓝 (0 : ℝ), V t ≠ 0 → ∃ a : ℝ, Y (γ t) = a • V t) :
    ∃ b : ℝ → ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), V t ≠ 0 ∧ Y (γ t) = b t • V t ∧
      DifferentiableAt ℝ b t ∧ D Y (γ t) (V t) = deriv b t • V t := by
  obtain ⟨w,hw⟩ : ∃ w, g.form (γ 0) (V 0) w ≠ 0 := by
    by_contra! h
    exact nz (g.eq_of_form_eq (by intro w; rw [h,map_zero,zero_apply]))
  let Z := extend E w
  let f := fun t => g.form (γ t) (Y (γ t)) (Z (γ t))
  let h := fun t => g.form (γ t) (V t) (Z (γ t))
  let b := fun t => f t / h t
  obtain ⟨s,hs,sm⟩ := exists_contMDiffOn_extend (k := ∞) I₀ E w
  have nh : h 0 ≠ 0 := by simpa only [h,Z,extend_apply_self] using hw
  have hz : CMDiffAt ∞ (T% Z) (γ 0) := sm.contMDiffAt hs
  have ch : ContinuousAt h 0 := (test_velocity met geo op h0 Z hz).continuousAt
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), V t ≠ 0 ∧ Y (γ t) = b t • V t ∧
      DifferentiableAt ℝ b t := by
    filter_upwards [line,ch.eventually_ne nh,op.mem_nhds h0,
      (geo.1.contMDiffAt (op.mem_nhds h0)).continuousAt.preimage_mem_nhds
        (interior_mem_nhds.mpr hs)] with t hl ht hj hzs
    have nv : V t ≠ 0 := fun e => ht (by dsimp only [h]; rw [e,map_zero,zero_apply])
    obtain ⟨a,ha⟩ := hl nv
    have hZ : CMDiffAt ∞ (T% Z) (γ t) := sm.contMDiffAt (mem_interior_iff_mem_nhds.mp hzs)
    have df : DifferentiableAt ℝ f t :=
      (pairing_rate met (geo.1.contMDiffAt (op.mem_nhds hj)) (hY _) hZ).differentiableAt
    have dh : DifferentiableAt ℝ h t := (test_velocity met geo op hj Z hZ).differentiableAt
    refine ⟨nv,?_,df.div dh ht⟩
    have fa : f t = a * h t := by dsimp only [f,h]; rw [ha,map_smul,smul_apply,smul_eq_mul]
    dsimp only [b]
    rw [fa,mul_div_cancel_right₀ _ ht,ha]
  refine ⟨b,?_⟩
  filter_upwards [near, eventually_eventually_nhds.mpr near,op.mem_nhds h0] with t h1 h2 hj
  exact ⟨h1.1,h1.2.1,h1.2.2,rate_factor met geo op hj Y hY h1.2.2 (h2.mono fun _ h => h.2.1)⟩

end TruthMines.Results.ErgoregionNullLifetime
