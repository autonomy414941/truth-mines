module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AffineReparam
public import TruthMines.Core.Geometry.Lorentzian.LocalIsometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Smooth affine gluing at a matching initial jet

Two actual geodesic extensions with a common point and velocity agree
on an open interval about the junction by the intrinsic geodesic
initial-jet uniqueness theorem in a common chart. Joining the two
representatives therefore gives one genuine smooth affine geodesic,
with its real causal tangent and exact sum of proper times.
-/

@[expose] public noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem velocity_germ {f g : ℝ → M} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    (curveVelocity (I := I₀) f t : E) = curveVelocity (I := I₀) g t := by
  have H := LorentzianMetric.tangentMap_congr_germ (I := 𝓘(ℝ,ℝ)) (J := I₀) h (1:ℝ)
  exact congrArg (fun z : TangentBundle I₀ M => (z.2 : E)) H

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem chartVelocity_germ (c : OpenPartialHomeomorph M E)
    {f g : ℝ → M} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    chartVelocity c f t = chartVelocity c g t := by
  unfold chartVelocity
  rw [h.self_of_nhds,velocity_germ h]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem geodesic_rate_germ (c : OpenPartialHomeomorph M E)
    {f g : ℝ → M} {t : ℝ} (h : f =ᶠ[𝓝 t] g)
    (rate : HasDerivAt (chartVelocity c g)
      (-mvfderiv I₀ c (g t)
        (D (AtlasChart.field c (chartVelocity c g t)) (g t)
          (AtlasChart.field c (chartVelocity c g t) (g t)))) t) :
    HasDerivAt (chartVelocity c f)
      (-mvfderiv I₀ c (f t)
        (D (AtlasChart.field c (chartVelocity c f t)) (f t)
          (AtlasChart.field c (chartVelocity c f t) (f t)))) t := by
  have eq : chartVelocity c f =ᶠ[𝓝 t] chartVelocity c g :=
    h.eventuallyEq_nhds.mono fun _ hs => chartVelocity_germ c hs
  rw [chartVelocity_germ c h,h.self_of_nhds]
  exact rate.congr_of_eventuallyEq eq

/-- Concatenate two actual affine geodesic pieces whose junction
parameter and genuine tangent velocities already match. The resulting
curve is a single genuine smooth affine geodesic with exact total proper
time. -/
theorem glue_affine_pieces
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {p r q : M} (c : SmoothCurvePiece I₀ p r) (e : SmoothCurvePiece I₀ r q)
    (hc : c.IsFutureCausal T) (he : e.IsFutureCausal T)
    (gc : c.IsAffineGeodesic D) (ge : e.IsAffineGeodesic D)
    (join : c.finish = e.start)
    (jet : (curveVelocity (I := I₀) c.curve c.finish : E) = curveVelocity (I := I₀) e.curve e.start) :
    ∃ f : SmoothCurvePiece I₀ p q, f.IsFutureCausal T ∧ f.IsAffineGeodesic D ∧
      f.properTime G = c.properTime G+e.properTime G := by
  obtain ⟨a,b,ha,hb,gc⟩ := gc
  obtain ⟨l,u,hl,hu,ge⟩ := ge
  let s := c.finish
  have sc : s ∈ Ioo a b := ⟨ha.trans c.ordered,hb⟩
  have se : s ∈ Ioo l u := by
    change c.finish ∈ Ioo l u
    rw [join]
    exact ⟨hl,e.ordered.trans hu⟩
  have cbase : c.curve s = r := c.finish_eq
  have ebase : e.curve s = r := by simpa only [s,join] using e.start_eq
  have baseeq : c.curve s = e.curve s := cbase.trans ebase.symm
  have vel : (curveVelocity (I := I₀) c.curve s : E) = curveVelocity (I := I₀) e.curve s := by
    change (curveVelocity (I := I₀) c.curve c.finish : E) = curveVelocity (I := I₀) e.curve c.finish
    rw [join] at *
    exact jet
  let chart := chartAt E r
  have atlas : chart ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas r
  have cr : r ∈ chart.source := mem_chart_source E r
  have sn : Ioo a b ∩ Ioo l u ∩ c.curve ⁻¹' chart.source ∩ e.curve ⁻¹' chart.source ∈ 𝓝 s :=
    inter_mem (inter_mem (inter_mem (isOpen_Ioo.mem_nhds sc) (isOpen_Ioo.mem_nhds se))
      ((gc.1.contMDiffAt (isOpen_Ioo.mem_nhds sc)).continuousAt.preimage_mem_nhds
        (chart.open_source.mem_nhds (cbase.symm ▸ cr))))
      ((ge.1.contMDiffAt (isOpen_Ioo.mem_nhds se)).continuousAt.preimage_mem_nhds
        (chart.open_source.mem_nhds (ebase.symm ▸ cr)))
  obtain ⟨δ,dp,sub⟩ := Metric.mem_nhds_iff.mp sn
  let J := Ioo (s-δ) (s+δ)
  have jsub : J ⊆ Ioo a b ∩ Ioo l u ∩ c.curve ⁻¹' chart.source ∩ e.curve ⁻¹' chart.source := by
    intro t ht
    apply sub
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have sj : s ∈ J := ⟨by linarith,by linarith⟩
  have Jc : IsGeodesicOn D c.curve J :=
    ⟨gc.1.mono (fun _ h => (jsub h).1.1.1),fun d hd t ht hc => gc.2 d hd t (jsub ht).1.1.1 hc⟩
  have Je : IsGeodesicOn D e.curve J :=
    ⟨ge.1.mono (fun _ h => (jsub h).1.1.2),fun d hd t ht hc => ge.2 d hd t (jsub ht).1.1.2 hc⟩
  have chartJet : chartVelocity chart c.curve s = chartVelocity chart e.curve s := by
    unfold chartVelocity
    rw [baseeq,vel]
  have common : EqOn c.curve e.curve J := chart_geodesic_eqOn D hreg chart atlas
    sj Jc Je (fun _ h => (jsub h).1.2) (fun _ h => (jsub h).2) baseeq chartJet
  let γ : ℝ → M := fun t => if t ≤ s then c.curve t else e.curve t
  have germC (t : ℝ) (ht : t ≤ s) : γ =ᶠ[𝓝 t] c.curve := by
    rcases ht.eq_or_lt with eq | lt
    · subst t
      filter_upwards [isOpen_Ioo.mem_nhds sj] with t ht
      by_cases h : t ≤ s
      · simp [γ,h]
      · simpa [γ,h] using (common ht).symm
    · filter_upwards [isOpen_Iio.mem_nhds lt] with t ht
      simp [γ,le_of_lt ht]
  have germE (t : ℝ) (ht : s ≤ t) : γ =ᶠ[𝓝 t] e.curve := by
    rcases ht.eq_or_lt with eq | lt
    · subst t
      filter_upwards [isOpen_Ioo.mem_nhds sj] with t ht
      by_cases h : t ≤ s
      · simpa [γ,h] using common ht
      · simp [γ,h]
    · filter_upwards [isOpen_Ioi.mem_nhds lt] with t ht
      simp [γ,not_le_of_gt ht]
  have left_dom (t : ℝ) (ht : t ∈ Ioo a u) (h : t ≤ s) : t ∈ Ioo a b :=
    ⟨ht.1,h.trans_lt sc.2⟩
  have right_dom (t : ℝ) (ht : t ∈ Ioo a u) (h : s ≤ t) : t ∈ Ioo l u :=
    ⟨se.1.trans_le h,ht.2⟩
  have smooth : ∀ t ∈ Ioo a u, ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t := by
    intro t ht
    by_cases h : t ≤ s
    · exact (gc.1.contMDiffAt (isOpen_Ioo.mem_nhds (left_dom t ht h))).congr_of_eventuallyEq (germC t h)
    · have h' := le_of_not_ge h
      exact (ge.1.contMDiffAt (isOpen_Ioo.mem_nhds (right_dom t ht h'))).congr_of_eventuallyEq (germE t h')
  have geo : IsGeodesicOn D γ (Ioo a u) := by
    refine ⟨fun t ht => (smooth t ht).contMDiffWithinAt,?_⟩
    intro d hd t ht hc'
    by_cases h : t ≤ s
    · have gh := germC t h
      exact geodesic_rate_germ d gh (gc.2 d hd t (left_dom t ht h) (gh.self_of_nhds ▸ hc'))
    · have h' := le_of_not_ge h
      have gh := germE t h'
      exact geodesic_rate_germ d gh (ge.2 d hd t (right_dom t ht h') (gh.self_of_nhds ▸ hc'))
  have ar : c.start < e.finish := c.ordered.trans (join.symm ▸ e.ordered)
  let f : SmoothCurvePiece I₀ p q :=
    ⟨c.start,e.finish,ar,γ,
      (germC c.start c.ordered.le).self_of_nhds.trans c.start_eq,
      (germE e.finish (by change c.finish ≤ e.finish; rw [join]; exact e.ordered.le)).self_of_nhds.trans e.finish_eq,
      fun t ht => smooth t ⟨ha.trans_le ht.1,ht.2.trans_lt hu⟩⟩
  refine ⟨f,?_,⟨a,u,ha,hu,geo⟩,?_⟩
  · intro t ht
    by_cases h : t ≤ s
    · have gh := germC t h
      change G.FutureCausalAt (T.field (γ t)) (curveVelocity (I := I₀) γ t) ∧ _
      rw [gh.self_of_nhds,velocity_germ gh]
      exact hc t ⟨ht.1,h⟩
    · have gh := germE t (le_of_not_ge h)
      change G.FutureCausalAt (T.field (γ t)) (curveVelocity (I := I₀) γ t) ∧ _
      rw [gh.self_of_nhds,velocity_germ gh]
      exact he t ⟨join ▸ le_of_not_ge h,ht.2⟩
  · have left : (∫ t in c.start..s, f.properTimeSpeed G t) = c.properTime G := by
      change (∫ t in c.start..s, f.properTimeSpeed G t) =
        ∫ t in c.start..s, c.properTimeSpeed G t
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le c.ordered.le] at ht
      have gh := germC t ht.2
      change Real.sqrt (-G.form (γ t) (curveVelocity (I := I₀) γ t)
        (curveVelocity (I := I₀) γ t)) = c.properTimeSpeed G t
      rw [gh.self_of_nhds,velocity_germ gh]
      rfl
    have right : (∫ t in s..e.finish, f.properTimeSpeed G t) = e.properTime G := by
      have sEq : s = e.start := join
      change (∫ t in s..e.finish, f.properTimeSpeed G t) =
        ∫ t in e.start..e.finish, e.properTimeSpeed G t
      rw [←sEq]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (sEq.symm ▸ e.ordered.le)] at ht
      have gh := germE t ht.1
      change Real.sqrt (-G.form (γ t) (curveVelocity (I := I₀) γ t)
        (curveVelocity (I := I₀) γ t)) = e.properTimeSpeed G t
      rw [gh.self_of_nhds,velocity_germ gh]
      rfl
    have sf : s ≤ e.finish := by change c.finish ≤ e.finish; rw [join]; exact e.ordered.le
    have i1 : IntervalIntegrable (f.properTimeSpeed G) volume c.start s :=
      (f.properTimeSpeed_continuousOn.mono (Icc_subset_Icc_right sf)).intervalIntegrable_of_Icc c.ordered.le
    have i2 : IntervalIntegrable (f.properTimeSpeed G) volume s e.finish :=
      (f.properTimeSpeed_continuousOn.mono (Icc_subset_Icc_left c.ordered.le)).intervalIntegrable_of_Icc sf
    have eq := intervalIntegral.integral_add_adjacent_intervals i1 i2
    rw [left,right] at eq
    exact eq.symm

/-- A maximizing concatenation of two affine causal geodesics is itself
represented by a genuine affine geodesic, with the exact sum of their
original proper times. -/
theorem glue_maximizing_pieces
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D) (tor : D.torsion = 0)
    {p r q : M} (c : SmoothCurvePiece I₀ p r) (e : SmoothCurvePiece I₀ r q)
    (hc : c.IsFutureCausal T) (he : e.IsFutureCausal T)
    (gc : c.IsAffineGeodesic D) (ge : e.IsAffineGeodesic D)
    (maximum : ∀ P : T.CausalChainWithin univ p q, P.length ≤ c.properTime G+e.properTime G) :
    ∃ f : SmoothCurvePiece I₀ p q, f.IsFutureCausal T ∧ f.IsAffineGeodesic D ∧
      f.properTime G = c.properTime G+e.properTime G := by
  obtain ⟨s,sp,vel⟩ := maximizing_junction_tangents hreg met tor c e hc he maximum
  let a := s⁻¹
  let b := e.start-a*c.finish
  have ap : 0 < a := inv_pos.mpr sp
  let e' := e.affineReparam a b ap
  have join : c.finish = e'.start := by
    change c.finish = (e.start-b)/a
    dsimp [b]
    field_simp
    ring
  have e'v := e.affineReparam_velocity a b ap
    (t := e'.start) ⟨le_rfl,e'.ordered.le⟩
  have pEq : a*e'.start+b = e.start := by rw [←join]; dsimp [b]; ring
  rw [pEq,vel,smul_smul,inv_mul_cancel₀ sp.ne',one_smul] at e'v
  obtain ⟨f,causal,geo,len⟩ := glue_affine_pieces hreg c e' hc
    (e.affineReparam_causal he a b ap) gc (e.affineReparam_geodesic ge a b ap) join e'v.symm
  exact ⟨f,causal,geo,len.trans (congrArg (c.properTime G+·)
    (e.affineReparam_properTime (G := G) a b ap))⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
