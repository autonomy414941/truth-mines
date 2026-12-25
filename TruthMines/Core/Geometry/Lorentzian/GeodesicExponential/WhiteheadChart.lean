module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.ShortGeodesic
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.WhiteheadBounds
import Mathlib.Tactic.Linarith

/-! # Local chart geometry for a genuine Whitehead neighborhood -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Bundle
open scoped ContDiff Topology Manifold
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

omit [CompleteSpace E] in
/-- A uniform quadratic acceleration bound on a small chart ball. Only
continuity of the actual spray is needed: use compactness of the unit velocity
ball and homogeneity, then shrink the base ball so the bound times its radius
is at most one. -/
theorem chartAcceleration_bound {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {U : Set E} (o : IsOpen U) {x₀ : E} (hx : x₀ ∈ U)
    (sm : ContDiffOn ℝ ∞ (spray Γ) (U ×ˢ (univ : Set E))) :
    ∃ R K : ℝ, 0 < R ∧ 0 < K ∧ K*R ≤ 1 ∧ closedBall x₀ R ⊆ U ∧
      ∀ x ∈ closedBall x₀ R, ∀ v : E, ‖Γ x v v‖ ≤ K*‖v‖^2 := by
  obtain ⟨δ,hδ,hU⟩ := Metric.isOpen_iff.mp o x₀ hx
  let R₀ := δ/2
  have Rpos : 0 < R₀ := by dsimp [R₀]; positivity
  have sub : closedBall x₀ R₀ ⊆ U := by
    intro x hx'
    apply hU
    exact mem_ball.mpr ((mem_closedBall.mp hx').trans_lt (by dsimp [R₀]; linarith))
  let A := closedBall x₀ R₀ ×ˢ closedBall (0:E) 1
  have compact : IsCompact A := (isCompact_closedBall x₀ R₀).prod (isCompact_closedBall (0:E) 1)
  let f (q : E × E) := ‖(spray Γ q).2‖
  have cont : ContinuousOn f A := (continuous_snd.comp_continuousOn
    (sm.continuousOn.mono (fun q hq => ⟨sub hq.1,trivial⟩))).norm
  obtain ⟨K₀,bnd⟩ := (compact.image_of_continuousOn cont).bddAbove
  let K := max K₀ 1
  have Kpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R := min R₀ K⁻¹
  have Rpos' : 0 < R := lt_min Rpos (inv_pos.mpr Kpos)
  have Rle : R ≤ R₀ := min_le_left _ _
  have KR : K*R ≤ 1 := by
    calc
      _ ≤ K*K⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) Kpos.le
      _ = 1 := mul_inv_cancel₀ Kpos.ne'
  refine ⟨R,K,Rpos',Kpos,KR,(closedBall_subset_closedBall Rle).trans sub,?_⟩
  intro x hx' v
  have xR : x ∈ closedBall x₀ R₀ := closedBall_subset_closedBall Rle hx'
  by_cases hv : v = 0
  · simp [hv]
  have vp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have nw : ‖w‖ = 1 := by
    simp [w,norm_smul,inv_mul_cancel₀ vp.ne']
  have vw : v = ‖v‖ • w := by simp [w,smul_smul,mul_inv_cancel₀ vp.ne']
  have wa : w ∈ closedBall (0:E) 1 := by rw [mem_closedBall,dist_zero_right,nw]
  have fw : f (x,w) ≤ K := (bnd ⟨(x,w),⟨xR,wa⟩,rfl⟩).trans (le_max_left _ _)
  have wB : ‖Γ x w w‖ ≤ K := by simpa [f,spray] using fw
  calc
    _ = ‖Γ x (‖v‖ • w) (‖v‖ • w)‖ := by rw [←vw]
    _ = ‖v‖^2 * ‖Γ x w w‖ := by
      simp [map_smul,smul_apply,norm_smul,pow_two,mul_assoc]
    _ ≤ K * ‖v‖^2 := by rw [mul_comm K]; gcongr

/-- The physical position and the connection acceleration of a geodesic
segment in a chart, without requiring it to stay in the chart outside the
unit parameter segment. -/
theorem chart_unit_segment_rates (D : Conn) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b) {γ : ℝ → M}
    (hγ : IsGeodesicOn D γ (Ioo a b))
    (maps : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ c.source) :
    (∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s => c (γ s)) (chartVelocity c γ t) t) ∧
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (chartVelocity c γ)
      (-AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
        (chartVelocity c γ t) (chartVelocity c γ t)) t) := by
  have sub : Icc (0:ℝ) 1 ⊆ Ioo a b := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  refine ⟨?_,?_⟩
  · intro t ht
    exact chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc (maps t ht))
      (hγ.1.contMDiffAt (isOpen_Ioo.mem_nhds (sub ht)))
  · intro t ht
    have rat := hγ.2 c hc t (sub ht) (maps t ht)
    rwa [←AtlasChart.connectionSymbol_apply (Module.finBasis ℝ E) c hc D (maps t ht)] at rat

/-- Initial-jet uniqueness on a whole closed unit segment. The two geodesics
can have different open parameter domains and need only be known to remain in
the chart on the closed segment itself. Smoothness and openness extend chart
membership slightly past both endpoints, so the existing chart uniqueness
theorem applies on a connected open interval. -/
theorem chart_geodesic_eqOn_unit (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {a b a' b' : ℝ} (ha : a < 0) (hb : 1 < b) (ha' : a' < 0) (hb' : 1 < b')
    {γ η : ℝ → M} (hγ : IsGeodesicOn D γ (Ioo a b))
    (hη : IsGeodesicOn D η (Ioo a' b'))
    (hγc : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ c.source)
    (hηc : ∀ t ∈ Icc (0:ℝ) 1, η t ∈ c.source)
    (hp : γ 0 = η 0) (hv : chartVelocity c γ 0 = chartVelocity c η 0) :
    EqOn γ η (Icc (0:ℝ) 1) := by
  have subγ : Icc (0:ℝ) 1 ⊆ Ioo a b := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  have subη : Icc (0:ℝ) 1 ⊆ Ioo a' b' := fun _ h => ⟨ha'.trans_le h.1,h.2.trans_lt hb'⟩
  let Q : Set ℝ := Ioo a b ∩ Ioo a' b' ∩ γ ⁻¹' c.source ∩ η ⁻¹' c.source
  have Qnear (t : ℝ) (ht : t ∈ Icc 0 1) : Q ∈ 𝓝 t := by
    have dg := (hγ.1.contMDiffAt (isOpen_Ioo.mem_nhds (subγ ht))).continuousAt
    have dn := (hη.1.contMDiffAt (isOpen_Ioo.mem_nhds (subη ht))).continuousAt
    exact inter_mem (inter_mem (inter_mem (isOpen_Ioo.mem_nhds (subγ ht)) (isOpen_Ioo.mem_nhds (subη ht)))
      (dg.preimage_mem_nhds (c.open_source.mem_nhds (hγc t ht))))
      (dn.preimage_mem_nhds (c.open_source.mem_nhds (hηc t ht)))
  obtain ⟨d₀,d₀p,d₀Q⟩ := Metric.mem_nhds_iff.mp (Qnear 0 (by norm_num))
  obtain ⟨d₁,d₁p,d₁Q⟩ := Metric.mem_nhds_iff.mp (Qnear 1 (by norm_num))
  let L := -d₀/2
  let H := 1+d₁/2
  have L0 : L < 0 := by dsimp [L]; linarith
  have H1 : 1 < H := by dsimp [H]; linarith
  have allQ : Ioo L H ⊆ Q := by
    intro t ht
    by_cases t0 : t < 0
    · apply d₀Q
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_neg t0]
      dsimp [L] at ht
      linarith [ht.1]
    by_cases t1 : 1 < t
    · apply d₁Q
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr t1)]
      dsimp [H] at ht
      linarith [ht.2]
    have ti : t ∈ Icc (0:ℝ) 1 := ⟨le_of_not_gt t0,le_of_not_gt t1⟩
    exact ⟨⟨⟨subγ ti,subη ti⟩,hγc t ti⟩,hηc t ti⟩
  have gsub : Ioo L H ⊆ Ioo a b := fun _ h => (allQ h).1.1.1
  have esub : Ioo L H ⊆ Ioo a' b' := fun _ h => (allQ h).1.1.2
  have ggeo : IsGeodesicOn D γ (Ioo L H) := ⟨hγ.1.mono gsub,fun d hd t ht h => hγ.2 d hd t (gsub ht) h⟩
  have egeo : IsGeodesicOn D η (Ioo L H) := ⟨hη.1.mono esub,fun d hd t ht h => hη.2 d hd t (esub ht) h⟩
  have hs0 : (0:ℝ) ∈ Ioo L H := ⟨L0,zero_lt_one.trans H1⟩
  have eq := chart_geodesic_eqOn D hreg c hc hs0 ggeo egeo
    (fun _ h => (allQ h).1.2) (fun _ h => (allQ h).2) hp hv
  intro t ht
  exact eq (show t ∈ Ioo L H from ⟨L0.trans_le ht.1,ht.2.trans_lt H1⟩)

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
