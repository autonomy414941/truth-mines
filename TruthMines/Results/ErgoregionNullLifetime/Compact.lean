module

public import TruthMines.Results.ErgoregionNullLifetime.Statement
import Mathlib.Analysis.Normed.Module.Basic

/-! Compactness in one fixed tangent fiber gives the sharp endpoint.
No auxiliary Riemannian metric or uniform local geodesic interval is used. -/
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

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem largest {C : Set TM} (hc : IsCompact C)
    {u : TM} (hu : u ∈ C) (nz : u.2 ≠ 0) :
    ∃ v ∈ C, v.2 ≠ 0 ∧ ∀ a : ℝ, 1 < a → scaleVector a v ∉ C := by
  let F := @TotalSpace.mk M E (TangentSpace I₀) u.1
  have cf : IsCompact (F ⁻¹' C) :=
    (totalSpaceMk_isClosedEmbedding E (TangentSpace I₀) u.1).isCompact_preimage hc
  let φ := mvfderiv I₀ (chartAt E u.1) u.1
  have inj : Function.Injective φ :=
    (AtlasChart.deriv_invertible _ (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source E _)).injective
  let f := fun x => ‖φ x‖
  have cont : Continuous f := φ.continuous.norm
  have hm : u.2 ∈ F ⁻¹' C := hu
  obtain ⟨v,hv,maxv⟩ := cf.exists_isMaxOn ⟨_,hm⟩ cont.continuousOn
  have pos : 0 < f v := lt_of_lt_of_le
    (norm_pos_iff.mpr (show φ u.2 ≠ 0 from fun h => nz (inj (h.trans (map_zero φ).symm))))
    (maxv hm)
  refine ⟨F v,hv,show v ≠ 0 from fun h => pos.ne' (by rw [h]; simp [f]),?_⟩
  intro a ha h
  have le : ‖φ (a • v)‖ ≤ f v := maxv (show a • v ∈ F ⁻¹' C from h)
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans ha)] at le
  exact (lt_mul_of_one_lt_left pos ha).not_ge le

private theorem time_shift {c a d t : ℝ} (hc : 0 < c) (hd : 0 < d)
    (ha : 1 + c*d ≤ a) (ht : t ∈ Icc (-(1/c)) 0) :
    (t-d)/a ∈ Icc (-(1/c)) 0 := by
  have ap : 0 < a := by linarith only [ha,mul_pos hc hd]
  refine ⟨(le_div_iff₀ ap).mpr ?_,div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (ht.2.trans hd.le)) ap.le⟩
  have eq : -(1/c) * (1 + c*d) = -(1/c) - d := by field_simp; ring
  exact (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr (by positivity))).trans
    (eq.le.trans (sub_le_sub ht.1 le_rfl))

/-- A compact set of initial phases closed under small forward steps
followed by at least linear velocity amplification cannot have the
whole backward interval of reciprocal length. -/
theorem compact_lifetime
    (D : Conn) (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
    {c : ℝ} (hc : 0 < c) {K : Set TM} (compact : IsCompact K)
    (some : ∃ v ∈ K, v.2 ≠ 0)
    (step : ∀ u ∈ K, u.2 ≠ 0 →
      ∃ d ∈ geodesicTimeDomain D hs u, 0 < d ∧ ∃ a : ℝ, 1 + c*d ≤ a ∧
        scaleVector a ((maximalGeodesicFlow D hs).flow d u) ∈ K) :
    ∃ u ∈ K, u.2 ≠ 0 ∧ -(1/c) ∉ geodesicTimeDomain D hs u := by
  by_contra! all
  let F := maximalGeodesicFlow D hs
  let J := Icc (-(1/c)) 0
  let f := fun z : ℝ × TM => F.flow z.1 z.2
  let C := f '' (J ×ˢ K)
  have dom : J ×ˢ K ⊆ F.domain := by
    rintro ⟨t,u⟩ ⟨ht,hu⟩
    change t ∈ geodesicTimeDomain D hs u
    by_cases z : u.2 = 0
    · obtain ⟨p,v⟩ := u
      change v = 0 at z
      subst v
      exact (zero_phase_fixed D hs p t).1
    exact (geodesicTimeDomain_interval D hs u).out (all u hu z)
      (geodesicTimeDomain_zero D hs u) ht
  have cc : IsCompact C := (isCompact_Icc.prod compact).image_of_continuousOn
    (F.smooth.continuousOn.mono dom)
  obtain ⟨v,hv,nz⟩ := some
  have incl : v ∈ C := ⟨(0,v),⟨⟨neg_nonpos.mpr (by positivity),le_rfl⟩,hv⟩,F.initial v⟩
  obtain ⟨w,⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩,nonzero,maximal⟩ := largest cc incl nz
  have nu : u.2 ≠ 0 := by
    intro z
    obtain ⟨p,v⟩ := u
    change v = 0 at z
    subst v
    apply nonzero
    change ((maximalGeodesicFlow D hs).flow t (TotalSpace.mk' E p (0 : TangentSpace I₀ p))).2 = 0
    rw [(zero_phase_fixed D hs p t).2]
  obtain ⟨d,hd,dp,a,ha,mem⟩ := step u hu nu
  have gt : 1 < a := by linarith only [ha,mul_pos hc dp]
  let s := (t-d)/a
  have eq : d + a*s = t := by
    dsimp [s]
    rw [mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans gt))]
    ring
  have back : (a*s, F.flow d u) ∈ F.domain :=
    (F.add_domain hd).mpr (by rw [eq]; exact dom (show (t,u) ∈ J ×ˢ K from ⟨ht,hu⟩))
  apply maximal a gt
  refine ⟨(s,scaleVector a (F.flow d u)),⟨time_shift hc dp ha ht,mem⟩,?_⟩
  change F.flow s (scaleVector a (F.flow d u)) = scaleVector a (F.flow t u)
  exact (rescale_forward D hs a _ back).2.trans
    (congrArg (scaleVector a) ((F.add_value hd back).symm.trans (congrArg (fun r => F.flow r u) eq)))

end TruthMines.Results.ErgoregionNullLifetime
