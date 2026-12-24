module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.Local

/-! # The genuine maximal time interval and its unique integral curve

All actual local solutions through the initial point give a common
value at any shared parameter, by Mathlib's intrinsic manifold
integral-curve uniqueness. The maximal domain is not a prescribed
uniform time interval; it is exactly the union of all witnessed open
intervals through time zero.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
variable (X : (p : M) → TangentSpace 𝓘(ℝ,E) p)

/-- A genuine local integral curve through the specified initial event
witnesses the value of the maximal flow at a given time. -/
def ValueWitness (p : M) (t : ℝ) (q : M) : Prop :=
  ∃ (a b : ℝ) (γ : ℝ → M), 0 ∈ Ioo a b ∧ t ∈ Ioo a b ∧
    γ 0 = p ∧ IsMIntegralCurveOn γ X (Ioo a b) ∧ γ t = q

/-- Actual maximal time interval, defined exclusively by witnessed
integral curves rather than by a prescribed radius. -/
def timeDomain (p : M) : Set ℝ := {t | ∃ q, ValueWitness X p t q}

/-- The unique value on the genuine domain of the flow. Its total
representative outside that domain is irrelevant. -/
def maximalFlow (t : ℝ) (p : M) : M := by
  classical
  exact if h : t ∈ timeDomain X p then Classical.choose h else p

variable {X}

section Elementary

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem witness_of_curve {p : M} {a b : ℝ} {γ : ℝ → M}
    (hz : 0 ∈ Ioo a b) (hp : γ 0 = p) (hg : IsMIntegralCurveOn γ X (Ioo a b))
    {t : ℝ} (ht : t ∈ Ioo a b) : ValueWitness X p t (γ t) :=
  ⟨a,b,γ,hz,ht,hp,hg,rfl⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem timeDomain_isOpen (p : M) : IsOpen (timeDomain X p) := by
  apply isOpen_iff_mem_nhds.2
  rintro t ⟨q,a,b,γ,hz,ht,hp,hg,_⟩
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun s hs => ⟨γ s,witness_of_curve hz hp hg hs⟩)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem timeDomain_ordConnected (p : M) : (timeDomain X p).OrdConnected := by
  refine ⟨?_⟩
  rintro s ⟨q,a,b,γ,hz,hs,hp,hg,_⟩ t ⟨q',c,d,η,hz',ht,hp',hg',_⟩ r hr
  by_cases h : r ≤ 0
  · exact ⟨γ r,witness_of_curve hz hp hg ⟨hs.1.trans_le hr.1,h.trans_lt hz.2⟩⟩
  · exact ⟨η r,witness_of_curve hz' hp' hg' ⟨hz'.1.trans (lt_of_not_ge h),hr.2.trans_lt ht.2⟩⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem flow_witness {p : M} {t : ℝ} (ht : t ∈ timeDomain X p) :
    ValueWitness X p t (maximalFlow X t p) := by
  rw [maximalFlow,dite_eq_left ht]
  exact Classical.choose_spec ht

end Elementary

variable (hX : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (X p)))
include hX

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- True local solutions through a common initial point agree at every
shared parameter of their open intervals. -/
theorem valueWitness_unique {p q q' : M} {t : ℝ} (h : ValueWitness X p t q) (h' : ValueWitness X p t q') :
    q = q' := by
  obtain ⟨a,b,γ,hz,ht,hp,hg,hq⟩ := h
  obtain ⟨c,d,η,hz',ht',hp',hg',hq'⟩ := h'
  have sub₁ : Ioo (max a c) (min b d) ⊆ Ioo a b :=
    Ioo_subset_Ioo (le_max_left ..) (min_le_left ..)
  have sub₂ : Ioo (max a c) (min b d) ⊆ Ioo c d :=
    Ioo_subset_Ioo (le_max_right ..) (min_le_right ..)
  have zero : (0:ℝ) ∈ Ioo (max a c) (min b d) := ⟨max_lt hz.1 hz'.1,lt_min hz.2 hz'.2⟩
  have equal := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless zero
    (hX.of_le (by simp)) (hg.mono sub₁) (hg'.mono sub₂) (hp.trans hp'.symm)
  exact hq.symm.trans ((equal ⟨max_lt ht.1 ht'.1,lt_min ht.2 ht'.2⟩).trans hq')

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Every genuinely witnessed value is the canonical maximal flow
value at that event and time. -/
theorem flow_eq_of_witness {p q : M} {t : ℝ} (h : ValueWitness X p t q) :
    maximalFlow X t p = q :=
  valueWitness_unique hX (flow_witness ⟨q,h⟩) h

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Original actual curves are retained exactly, on the entire domain
of any witnessed local integral curve. -/
theorem flow_eqOn_curve {p : M} {a b : ℝ} {γ : ℝ → M}
    (hz : 0 ∈ Ioo a b) (hp : γ 0 = p) (hg : IsMIntegralCurveOn γ X (Ioo a b)) :
    EqOn (fun t => maximalFlow X t p) γ (Ioo a b) :=
  fun _ ht => flow_eq_of_witness hX (witness_of_curve hz hp hg ht)

omit [T2Space M] in
/-- Zero is in every maximal interval. -/
theorem zero_mem_timeDomain (p : M) : 0 ∈ timeDomain X p := by
  obtain ⟨F⟩ := exists_localFlowAt X hX p
  have hz : (0:ℝ) ∈ Ioo (-F.radius) F.radius := ⟨by linarith [F.radius_pos],F.radius_pos⟩
  exact ⟨p,-F.radius,F.radius,(fun t => F.flow t p),hz,hz,F.zero p F.point_mem,
    F.integral p F.point_mem,F.zero p F.point_mem⟩

theorem flow_zero (p : M) : maximalFlow X 0 p = p := by
  obtain ⟨q,a,b,γ,hz,ht,hp,hg,hq⟩ := zero_mem_timeDomain hX p
  exact flow_eq_of_witness hX ⟨a,b,γ,hz,ht,hp,hg,hp⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The canonical maximal time curve is an actual Mathlib integral
curve on the entire maximal interval. -/
theorem flow_integral (p : M) : IsMIntegralCurveOn (fun t => maximalFlow X t p) X (timeDomain X p) := by
  intro t ht
  obtain ⟨a,b,γ,hz,ht',hp,hg,hqt⟩ := flow_witness ht
  have ev : (fun s => maximalFlow X s p) =ᶠ[𝓝 t] γ :=
    by filter_upwards [isOpen_Ioo.mem_nhds ht'] with u hu
       exact flow_eqOn_curve hX hz hp hg hu
  have d := (hg t ht').hasMFDerivAt (isOpen_Ioo.mem_nhds ht')
  apply HasMFDerivAt.hasMFDerivWithinAt
  have d' := d.congr_of_eventuallyEq_abuse ev
  rw [hqt] at d'
  exact d'

omit hX [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Every pair of parameters in an open order-connected subset of
the real line is contained in a bounded open interval lying in that set. -/
theorem common_interval {J : Set ℝ} (oJ : IsOpen J) (ord : J.OrdConnected)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    ∃ a b : ℝ, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Ioo a b ⊆ J := by
  have hm : min s t ∈ J := by rcases le_total s t with h | h; simpa [min_eq_left h] using hs; simpa [min_eq_right h] using ht
  have hM : max s t ∈ J := by rcases le_total s t with h | h; simpa [max_eq_right h] using ht; simpa [max_eq_left h] using hs
  obtain ⟨ε,ep,hε⟩ := Metric.mem_nhds_iff.1 (oJ.mem_nhds hm)
  obtain ⟨δ,dp,hδ⟩ := Metric.mem_nhds_iff.1 (oJ.mem_nhds hM)
  let a := min s t-ε/2
  let b := max s t+δ/2
  have ha : a ∈ J := hε (by rw [Metric.mem_ball,Real.dist_eq]; dsimp [a]; rw [show min s t - ε / 2 - min s t = -(ε/2) by ring,abs_neg,abs_of_pos (by positivity : 0 < ε/2)]; linarith)
  have hb : b ∈ J := hδ (by rw [Metric.mem_ball,Real.dist_eq]; dsimp [b]; rw [show max s t + δ / 2 - max s t = δ/2 by ring,abs_of_pos (by positivity : 0 < δ/2)]; linarith)
  exact ⟨a,b,⟨by dsimp [a]; linarith [min_le_left s t],by dsimp [b]; linarith [le_max_left s t]⟩,
    ⟨by dsimp [a]; linarith [min_le_right s t],by dsimp [b]; linarith [le_max_right s t]⟩,
    Ioo_subset_Icc_self.trans (ord.out ha hb)⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Maximality against arbitrary open interval domains, including
unbounded intervals. Every such genuine integral curve is contained in
the constructed maximal domain and agrees with its time curve. -/
theorem flow_maximal {p : M} {J : Set ℝ} {γ : ℝ → M}
    (oJ : IsOpen J) (ord : J.OrdConnected) (hz : 0 ∈ J)
    (hp : γ 0 = p) (hg : IsMIntegralCurveOn γ X J) :
    J ⊆ timeDomain X p ∧ EqOn (fun t => maximalFlow X t p) γ J := by
  have witness (t : ℝ) (ht : t ∈ J) : ValueWitness X p t (γ t) := by
    obtain ⟨a,b,h0,ht',sub⟩ := common_interval oJ ord hz ht
    exact witness_of_curve h0 hp (hg.mono sub) ht'
  exact ⟨fun _ h => ⟨_,witness _ h⟩,fun _ h => flow_eq_of_witness hX (witness _ h)⟩

end TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
