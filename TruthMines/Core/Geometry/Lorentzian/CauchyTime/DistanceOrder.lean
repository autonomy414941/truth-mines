module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.TimeSeparation
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.PushUp

/-! # Native real Lorentzian distance and the causal order

The proper-time supremum is monotone when a genuine causally related
endpoint is extended. Under global hyperbolicity its real value is
strictly positive exactly on chronological pairs.
-/

@[expose] public noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Extending the final endpoint by any causal chain cannot decrease
the extended proper-time supremum. -/
theorem timeSeparation_mono_right {p q r : M} (h : T.Causal p q) :
    timeSeparation T r p ≤ timeSeparation T r q := by
  obtain ⟨Q⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).2 h)
  unfold timeSeparation
  apply sSup_le
  rintro l ⟨P,rfl⟩
  have h := length_le_timeSeparation (P.append Q)
  rw [TimeOrientation.CausalChainWithin.length_append] at h
  exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right Q.length_nonneg)).trans h

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Extending the initial endpoint backwards by any causal chain cannot
decrease the extended proper-time supremum. -/
theorem timeSeparation_mono_left {p q r : M} (h : T.Causal p q) :
    timeSeparation T q r ≤ timeSeparation T p r := by
  obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).2 h)
  unfold timeSeparation
  apply sSup_le
  rintro l ⟨Q,rfl⟩
  have h := length_le_timeSeparation (P.append Q)
  rw [TimeOrientation.CausalChainWithin.length_append] at h
  exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left P.length_nonneg)).trans h

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A true timelike piece with nondegenerate parameter interval has
strictly positive proper time. -/
theorem timelikePiece_positive_distance {p q : M} (h : T.TimelikePiece p q) :
    0 < timeSeparation T p q := by
  obtain ⟨c,hc⟩ := h
  have len : 0 < c.properTime G := by
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (c.properTimeSpeed_continuousOn.intervalIntegrable_of_Icc c.ordered.le)
      (fun t ht => Real.sqrt_pos.2 (neg_pos.2 (hc.2 t (Ioo_subset_Icc_self ht)).1)) c.ordered
  have bound := length_le_timeSeparation (c.asChain hc.isFutureCausal)
  rw [c.length_asChain hc.isFutureCausal] at bound
  exact (ENNReal.ofReal_pos.2 len).trans_le bound

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Chronology implies positive true extended Lorentzian distance. -/
theorem chronological_positive_distance {p q : M} (h : T.Chronological p q) :
    0 < timeSeparation T p q := by
  induction h with
  | single h => exact timelikePiece_positive_distance h
  | tail _ h ih => exact ih.trans_le (timeSeparation_mono_right (Relation.ReflTransGen.single h.causalPiece))

/-- A chronological pair cannot have equal endpoints in a strongly
causal spacetime, because its positive proper-time length contradicts the
zero-endpoint maximum. -/
theorem stronglyCausal_chronological_ne (strong : T.StronglyCausal) {p q : M}
    (h : T.Chronological p q) : p ≠ q := by
  intro eq
  subst q
  have positive := chronological_positive_distance h
  rw [timeSeparation_self strong p] at positive
  exact not_lt_zero positive

variable [T2Space M]

/-- The real-valued form of the established proper-time supremum. All
uses as a distance below are under the finiteness theorem of global
hyperbolicity. -/
def realTimeSeparation (T : TimeOrientation G) (p q : M) : ℝ :=
  (timeSeparation T p q).toReal

/-- Positive extended distance is precisely chronology in a globally
hyperbolic spacetime, by the actual attained affine maximum. -/
theorem globallyHyperbolic_positive_distance_iff (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q)) {p q : M} :
    0 < timeSeparation T p q ↔ T.Chronological p q := by
  refine ⟨?_,chronological_positive_distance⟩
  intro positive
  have neq : p ≠ q := by
    intro h
    subst q
    rw [timeSeparation_self strong p] at positive
    exact not_lt_zero positive
  have causal : T.Causal p q := by
    by_contra h
    rw [timeSeparation_of_not_causal h] at positive
    exact not_lt_zero positive
  obtain ⟨D,met,_,c,hc,gc,eq⟩ := avez_seifert_timeSeparation strong causal neq (compact p q)
  rw [eq,ENNReal.ofReal_pos] at positive
  exact Relation.TransGen.single ⟨c,c.timelike_of_affine_positive_length met gc hc positive⟩

/-- Real distance positivity is exactly chronology; no positive value
at infinity can be lost because global hyperbolicity gives finiteness. -/
theorem globallyHyperbolic_realTimeSeparation_pos_iff (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q)) {p q : M} :
    0 < realTimeSeparation T p q ↔ T.Chronological p q := by
  have h := globallyHyperbolic_timeSeparation_finite strong compact p q
  rw [realTimeSeparation,ENNReal.toReal_pos_iff, and_iff_left (lt_top_iff_ne_top.mpr h)]
  exact globallyHyperbolic_positive_distance_iff strong compact

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
