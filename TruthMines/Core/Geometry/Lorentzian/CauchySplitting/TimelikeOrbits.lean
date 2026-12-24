module

public import TruthMines.Core.Geometry.Lorentzian.CauchySplitting.TimelikeField

/-! # Actual maximal timelike orbits are endpoint-free

If an endpoint existed, then a fixed small positive or negative time
slice at the limit event would be defined eventually along the curve.
The shifted parameter tends to the same end, and continuity of the
slice would make the limit event fixed by a nonzero timelike
translation. Strong causality excludes this. The argument handles
finite and infinite parameter endpoints simultaneously.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CauchySplitting.TimelikeMaximalFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open GeodesicExponential
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable (F : TimelikeMaximalFlow T)

/-- The genuine time interval of the orbit through a point. -/
def orbitDomain (p : M) : Set ℝ := {t | (t,p) ∈ F.native.domain}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem orbitDomain_open (p : M) : IsOpen (F.orbitDomain p) :=
  F.native.open_domain.preimage (continuous_id.prodMk continuous_const)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem orbitDomain_zero (p : M) : 0 ∈ F.orbitDomain p :=
  F.native.zero_mem p

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem orbitDomain_ordConnected (p : M) : (F.orbitDomain p).OrdConnected :=
  F.native.interval p

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- The entire actual orbit is smooth future timelike on its maximal
interval, because the actual tangent velocity equals the given field. -/
theorem orbit_timelike (p : M) :
    T.IsFutureTimelikeCurveOn (F.orbitDomain p) (fun t => F.native.flow t p) := by
  refine ⟨F.native.trajectory_smooth p,?_⟩
  intro t ht
  have d := (F.native.integral p t ht).hasMFDerivAt ((F.orbitDomain_open p).mem_nhds ht)
  have vel : curveVelocity (I := I₀) (fun s => F.native.flow s p) t = F.field (F.native.flow t p) := by
    unfold curveVelocity
    rw [d.mfderiv]
    change (1:ℝ) • F.field (F.native.flow t p) = _
    rw [one_smul]
  rw [vel]
  exact F.future _

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- Increasing parameter values on an actual smooth timelike orbit
are chronologically related in the existing native relation. -/
theorem orbit_chronological {p : M} {s t : ℝ}
    (hs : s ∈ F.orbitDomain p) (ht : t ∈ F.orbitDomain p) (st : s < t) :
    T.Chronological (F.native.flow s p) (F.native.flow t p) := by
  have sub : Icc s t ⊆ F.orbitDomain p := (F.orbitDomain_ordConnected p).out hs ht
  have h := F.orbit_timelike p
  let c : SmoothCurvePiece I₀ (F.native.flow s p) (F.native.flow t p) :=
    ⟨s,t,st,(fun t => F.native.flow t p),rfl,rfl,fun _ hs =>
      h.1.contMDiffAt ((F.orbitDomain_open p).mem_nhds (sub hs))⟩
  exact Relation.TransGen.single ⟨c,h.mono sub⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- Nondecreasing parameter values on the same orbit are causally
related, including the reflexive case. -/
theorem orbit_causal {p : M} {s t : ℝ}
    (hs : s ∈ F.orbitDomain p) (ht : t ∈ F.orbitDomain p) (st : s ≤ t) :
    T.Causal (F.native.flow s p) (F.native.flow t p) := by
  rcases st.eq_or_lt with eq | lt
  · subst t
    exact Relation.ReflTransGen.refl
  · exact (F.orbit_chronological hs ht lt).causal

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- Every event has both positive and negative sufficiently small
parameters in its actual maximal interval. -/
theorem small_times (q : M) : ∃ δ : ℝ, 0 < δ ∧
    δ ∈ F.orbitDomain q ∧ -δ ∈ F.orbitDomain q := by
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.1 ((F.orbitDomain_open q).mem_nhds (F.orbitDomain_zero q))
  refine ⟨ε/2,by positivity,sub ?_,sub ?_⟩
  · rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  · rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos (by positivity : 0 < ε/2)]
    linarith

/-- Maximal future timelike orbits have neither a past nor a future
endpoint, regardless of whether their parameter endpoints are
finite. No complete timelike field hypothesis is used. -/
theorem orbit_endpointFree (strong : T.StronglyCausal) (p : M) :
    EndpointFreeOn (fun t => F.native.flow t p) (F.orbitDomain p) univ := by
  classical
  let J := F.orbitDomain p
  let _ : Nonempty J := ⟨⟨0,F.orbitDomain_zero p⟩⟩
  let γ : J → M := fun t => F.native.flow t.1 p
  intro q _
  obtain ⟨δ,δp,hd,hn⟩ := F.small_times q
  constructor
  · intro limit
    change Tendsto γ atBot (𝓝 q) at limit
    let shift (t : J) : J :=
      if h : t.1 + (-δ) ∈ J then ⟨t.1 + (-δ),h⟩ else t
    have le (t : J) : shift t ≤ t := by
      dsimp [shift]
      split
      · change t.1+(-δ) ≤ t.1
        linarith
      · exact le_rfl
    have st : Tendsto shift atBot atBot :=
      tendsto_atBot.2 fun a => (eventually_le_atBot a).mono (fun t h => (le t).trans h)
    have near : ∀ᶠ t in atBot, (-δ,γ t) ∈ F.native.domain :=
      limit.eventually ((F.native.open_slice (-δ)).mem_nhds hn)
    have ev : (γ ∘ shift) =ᶠ[atBot] fun t => F.native.flow (-δ) (γ t) := by
      filter_upwards [near] with t ht
      have mem : t.1+(-δ) ∈ J := (F.native.add_domain t.2).1 ht
      change F.native.flow (shift t).1 p = _
      rw [show shift t = ⟨t.1+(-δ),mem⟩ from by simp only [shift,dite_eq_left mem]]
      exact F.native.add_value t.2 ht
    have cont := (F.native.smooth_slice (-δ)).continuousOn.continuousAt
      ((F.native.open_slice (-δ)).mem_nhds hn)
    have eq := tendsto_nhds_unique_of_eventuallyEq (limit.comp st) (cont.tendsto.comp limit) ev
    have ch := F.orbit_chronological hn (F.orbitDomain_zero q) (show -δ < 0 by linarith)
    rw [←eq,F.native.initial] at ch
    exact stronglyCausal_chronological_ne strong ch rfl
  · intro limit
    change Tendsto γ atTop (𝓝 q) at limit
    let shift (t : J) : J := if h : t.1+δ ∈ J then ⟨t.1+δ,h⟩ else t
    have le (t : J) : t ≤ shift t := by
      dsimp [shift]
      split
      · change t.1 ≤ t.1+δ
        linarith
      · exact le_rfl
    have st : Tendsto shift atTop atTop :=
      tendsto_atTop.2 fun a => (eventually_ge_atTop a).mono (fun t h => h.trans (le t))
    have near : ∀ᶠ t in atTop, (δ,γ t) ∈ F.native.domain :=
      limit.eventually ((F.native.open_slice δ).mem_nhds hd)
    have ev : (γ ∘ shift) =ᶠ[atTop] fun t => F.native.flow δ (γ t) := by
      filter_upwards [near] with t ht
      have mem : t.1+δ ∈ J := (F.native.add_domain t.2).1 ht
      change F.native.flow (shift t).1 p = _
      rw [show shift t = ⟨t.1+δ,mem⟩ from by simp only [shift,dite_eq_left mem]]
      exact F.native.add_value t.2 ht
    have cont := (F.native.smooth_slice δ).continuousOn.continuousAt
      ((F.native.open_slice δ).mem_nhds hd)
    have eq := tendsto_nhds_unique_of_eventuallyEq (limit.comp st) (cont.tendsto.comp limit) ev
    have ch := F.orbit_chronological (F.orbitDomain_zero q) hd δp
    rw [F.native.initial,←eq] at ch
    exact stronglyCausal_chronological_ne strong ch rfl

/-- Every native Cauchy set has exactly one intersection parameter
on every actual timelike maximal orbit. -/
theorem cauchy_hit_existsUnique (strong : T.StronglyCausal) {A : Set M}
    (hA : T.IsCauchyOn A univ) (p : M) :
    ∃! t, t ∈ F.orbitDomain p ∧ F.native.flow t p ∈ A :=
  hA.2 _ ⟨0,F.orbitDomain_zero p⟩ (F.orbitDomain_open p) (F.orbitDomain_ordConnected p)
    _ (F.orbit_timelike p) (fun _ _ => mem_univ _) (F.orbit_endpointFree strong p)

end TruthMines.Core.Geometry.Lorentzian.CauchySplitting.TimelikeMaximalFlow
