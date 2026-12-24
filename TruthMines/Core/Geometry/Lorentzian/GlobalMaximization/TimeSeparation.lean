module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AffineEnergy
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.CompactEndpointGraph
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Joint continuity of the global Lorentzian time separation

Minguzzi, Lorentzian causality theory (2019), Theorem 4.124 and
Proposition 4.118; Minguzzi and Sánchez, The causal hierarchy of
spacetimes (2008), Theorem 3.83(3).

In the native finite piecewise smooth regular causal relation and
the traditional strong causality and compact diamond formulation
of global hyperbolicity, the extended time separation is finite and
jointly continuous. Positive-length affine maximizers are timelike;
trimming both endpoints gives nearby curves with arbitrarily close
proper time. The upper bound and causal closedness follow from a
single genuine compact weighted path graph for each endpoint
neighborhood, even at null and unrelated pairs.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff ENNReal
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}

/-- Lower semicontinuity at every pair, by retaining an actual interior
subpiece of a positive-length maximizing affine geodesic. The missing
ends are timelike and therefore can be varied independently. -/
theorem globallyHyperbolic_timeSeparation_eventually_gt (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q)) (z : M × M)
    {a : ℝ≥0∞} (ha : a < timeSeparation T z.1 z.2) :
    ∀ᶠ w in 𝓝 z, a < timeSeparation T w.1 w.2 := by
  rcases z with ⟨p,q⟩
  have neq : p ≠ q := by
    intro eq
    subst q
    rw [timeSeparation_self strong p] at ha
    exact not_lt_zero ha
  have causal : T.Causal p q := by
    by_contra h
    change a < timeSeparation T p q at ha
    rw [timeSeparation_of_not_causal h] at ha
    exact not_lt_zero ha
  obtain ⟨D,met,tor,c,hc,gc,dist⟩ := avez_seifert_timeSeparation strong causal neq (compact p q)
  change a < timeSeparation T p q at ha
  rw [dist] at ha
  have ane : a ≠ ⊤ := ne_top_of_lt ha
  have r : a.toReal < c.properTime G := by
    rw [←ENNReal.ofReal_toReal ane] at ha
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 ha
  have positive : 0 < c.properTime G := ENNReal.toReal_nonneg.trans_lt r
  have tc := c.timelike_of_affine_positive_length met gc hc positive
  let v := c.properTimeSpeed G c.start
  have vp : 0 < v := by
    rw [c.affine_length met gc] at positive
    exact pos_of_mul_pos_right positive (sub_nonneg.mpr c.ordered.le)
  let δ := min ((c.finish-c.start)/4) ((c.properTime G-a.toReal)/(4*v))
  have δp : 0 < δ := lt_min (by linarith [c.ordered])
    (div_pos (sub_pos.mpr r) (by positivity))
  have δmax : δ ≤ (c.finish-c.start)/4 := min_le_left _ _
  have δlen : δ*(4*v) ≤ c.properTime G-a.toReal :=
    (le_div_iff₀ (by positivity : 0 < 4*v)).1 (min_le_right _ _)
  let s := c.start+δ
  let t := c.finish-δ
  have hs : s ∈ Ioo c.start c.finish := by
    dsimp [s]
    exact ⟨by linarith,by linarith [c.ordered]⟩
  have ht : t ∈ Ioo c.start c.finish := by
    dsimp [t]
    exact ⟨by linarith [c.ordered],by linarith⟩
  have st : s < t := by dsimp [s,t]; linarith [c.ordered]
  let m := c.restrict hs.1.le ht.2.le st
  have mc := hc.restrict hs.1.le ht.2.le st
  have ml : a.toReal < m.properTime G := by
    have eq : m.properTime G = (t-s)*v := c.affine_restrict_length met gc hs.1.le ht.2.le st
    have len : c.properTime G = (c.finish-c.start)*v := c.affine_length met gc
    rw [eq]
    dsimp [s,t]
    nlinarith only [δlen,len,r]
  have ma : a < ENNReal.ofReal (m.properTime G) := by
    rw [←ENNReal.ofReal_toReal ane]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 ml
  have left : T.Chronological p (c.curve s) := Relation.TransGen.single
    ⟨c.initialPart hs,tc.mono (fun _ h => ⟨h.1,h.2.trans hs.2.le⟩)⟩
  have right : T.Chronological (c.curve t) q := Relation.TransGen.single
    ⟨c.terminalPart ht,tc.mono (fun _ h => ⟨ht.1.le.trans h.1,h.2⟩)⟩
  have cf : ContinuousAt (fun w : M × M => w.1) (p,q) := continuous_fst.continuousAt
  have cs : ContinuousAt (fun w : M × M => w.2) (p,q) := continuous_snd.continuousAt
  have evL : ∀ᶠ w : M × M in 𝓝 (p,q), T.Chronological w.1 (c.curve s) :=
    cf.tendsto.eventually left.eventually_left
  have evR : ∀ᶠ w : M × M in 𝓝 (p,q), T.Chronological (c.curve t) w.2 :=
    cs.tendsto.eventually right.eventually_right
  filter_upwards [evL,evR] with w wl wr
  obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).2 wl.causal)
  obtain ⟨Q⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).2 wr.causal)
  let A := (P.append (m.asChain mc)).append Q
  have bound : m.properTime G ≤ A.length := by
    simp only [A,TimeOrientation.CausalChainWithin.length_append,m.length_asChain mc]
    linarith [P.length_nonneg,Q.length_nonneg]
  exact ma.trans_le ((ENNReal.ofReal_le_ofReal bound).trans (length_le_timeSeparation A))

/-- **Joint continuity of Lorentzian time separation (Minguzzi 4.124,
Minguzzi--Sánchez 3.83(3)).** The theorem applies everywhere, including
on the diagonal, all null pairs, and every unrelated pair. -/
theorem globallyHyperbolic_timeSeparation_continuous (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q)) :
    Continuous (fun z : M × M => timeSeparation T z.1 z.2) := by
  apply continuous_iff_continuousAt.2
  intro z
  exact tendsto_order.2
    ⟨fun _ ha => globallyHyperbolic_timeSeparation_eventually_gt strong compact z ha,
     fun _ hb => globallyHyperbolic_timeSeparation_eventually_lt strong compact z hb⟩

/-- The usual real-valued distance is jointly continuous, since all
global time separations are finite in the globally hyperbolic case. -/
theorem globallyHyperbolic_realDistance_continuous (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q)) :
    Continuous (fun z : M × M => (timeSeparation T z.1 z.2).toReal) := by
  apply continuous_iff_continuousAt.2
  intro z
  have h : ContinuousAt (fun z : M × M => timeSeparation T z.1 z.2) z :=
    (globallyHyperbolic_timeSeparation_continuous strong compact).continuousAt
  exact ContinuousAt.comp (f := fun w : M × M => timeSeparation T w.1 w.2) (x := z)
    (ENNReal.continuousAt_toReal (globallyHyperbolic_timeSeparation_finite strong compact z.1 z.2)) h

/-- **Causal simplicity (Minguzzi 4.118)** in the same native convention:
the global causal relation is antisymmetric and jointly closed. -/
theorem globallyHyperbolic_causal_simplicity (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q)) :
    (∀ p q : M, T.Causal p q → T.Causal q p → p = q) ∧
      IsClosed {z : M × M | T.Causal z.1 z.2} :=
  ⟨fun _ _ => stronglyCausal_antisymm strong,globallyHyperbolic_isClosed_causal strong compact⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
