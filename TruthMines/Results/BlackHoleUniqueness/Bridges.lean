/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Geometry.Lorentzian.CausalChartCone
public import TruthMines.Core.Geometry.Lorentzian.CauchyChart
public import TruthMines.Results.BlackHoleUniqueness.Witness

/-!
# Causality, Specification-Fidelity, Properness, and Ergosurface-`(E)` Bridges

Connects `TruthMines.Results.BlackHoleUniqueness.Statement` directly to `TruthMines.Core`,
machine-verifying (zero proof placeholders) the specification-fidelity identities from Chruściel–Lopes Costa–
Heusler (*Living Rev. Relativ.* **15**:7 (2012)), A. F. Radu's stationary flow properness and
nowhere-vanishing Killing theorem on `⟨⟨M_ext⟩⟩` (`arXiv:2609.23872`, Prop. 2.1), ergoregion
confinement of `T`-orthogonal null geodesics, and the unconditional implication from Orthogonal
Non-Trapping (`NT`) to Alexakis's non-degenerate ergosurface gradient condition `(E)`
(`arXiv:2612.32747v1`):

1. **Specification-Fidelity & Causality Theorems (zero proof placeholders)**:
   * `futureEventHorizon_eq_frontier_doc`: `∂I⁻(M_ext) ∩ I⁺(M_ext) = ∂⟨⟨M_ext⟩⟩ ∩ I⁺(M_ext)`
     (matching eqs. `(2.12)` and `(2.23)` of the 2012 survey).
   * `doc_causally_convex` & `slice_acausal_iff_ambient_acausal`: `⟨⟨M_ext⟩⟩` is causally convex in
     ambient `M` via `TruthMines.Core` push-up (`Chronological.trans_causal`,
     `Causal.trans_chronological`), so `⟨⟨M_ext⟩⟩`-acausality of `𝒮` equals ambient `M`-acausality.
   * `IsIPlusRegularSlice.isClosed_sliceBoundary` & `IsIPlusRegularSlice.isCompact_sliceBoundary`:
     `∂𝒮 = closure 𝒮 \ 𝒮` is closed and compact.
   * `IsWeakConjecture34Slice` & `IsIPlusRegularSlice.toIsWeakConjecture34Slice`: bridges
     Definition 2.1 `I⁺`-regularity to Conjecture 3.4's weaker boundary condition
     `∂𝒮 ⊆ M \ ⟨⟨M_ext⟩⟩`.
   * `bernal_sanchez_level_set_isCauchyOn` and `not_mapsTo_compact_of_inextendible_future_causal`.

2. **Stationary Flow Properness & Non-Vanishing of `T` on `⟨⟨M_ext⟩⟩` (zero proof placeholders)**:
   * `SmoothStationaryVacuumBlackHole4.end_subset_doc`: `M_ext ⊆ ⟨⟨M_ext⟩⟩`.
   * `SmoothStationaryVacuumBlackHole4.exists_chronological_shift_on_end`: clopen chronological
     transitivity across connected `M_ext` under `Φ_T`.
   * `SmoothStationaryVacuumBlackHole4.stationary_orbit_endpointFreeOn_doc` &
     `SmoothStationaryVacuumBlackHole4.killing_ne_zero_on_doc`: every `Φ_T`-orbit in `⟨⟨M_ext⟩⟩` is
     endpoint-free (cluster-point-free) in `⟨⟨M_ext⟩⟩`, and `T p ≠ 0` at every `p ∈ ⟨⟨M_ext⟩⟩`.

3. **Intrinsic `NT`, Ergoregion Confinement & Deduction of Ergosurface Condition `(E)` (zero proof placeholders)**:
   * `ergoregion_nonneg_of_orthogonal_null_vector`, `mapsTo_closedErgoregion_of_orthogonal_null_geodesic`,
     `satisfiesOrthogonalNontrapping_of_timelike_killing`, and `orthogonal_null_disjoint_outer_end`.
   * `null_orthogonal_nonneg` & `collinear_of_null_orthogonal`: Lorentzian null-orthogonality
     positive-semidefiniteness and collinearity.
   * `SmoothStationaryVacuumBlackHole4.ergosurface_condition_E_of_orthogonalNontrapping`: on every
     `SmoothStationaryVacuumBlackHole4` satisfying `SatisfiesOrthogonalNontrapping` on `⟨⟨M_ext⟩⟩`,
     every ergosurface point `p ∈ ⟨⟨M_ext⟩⟩` (`g(T p, T p) = 0`) has strictly spacelike stationary
     acceleration `0 < g(D_cov T p (T p), D_cov T p (T p))` (Alexakis's Condition `(E)`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Bundle Filter Function Set
open TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Manifold Topology

namespace TruthMines.Results.BlackHoleUniqueness

/-! ## 1. Horizon Frontier Identity, Causal Convexity, Compactness of `∂𝒮`, and Cauchy Bridges -/

/-- Openness of the domain of outer communications `⟨⟨M_ext⟩⟩ = I⁺(M_ext) ∩ I⁻(M_ext)`. -/
theorem isOpen_domainOfOuterCommunications
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g) (M_ext : Set M) :
    IsOpen (domainOfOuterCommunications g T_orient M_ext) :=
  (T_orient.isOpen_chronologicalFuture M_ext).inter (T_orient.isOpen_chronologicalPast M_ext)

/-- Disjointness of the future event horizon `ℰ⁺ = ∂I⁻(M_ext) ∩ I⁺(M_ext)` and `⟨⟨M_ext⟩⟩`. -/
theorem disjoint_futureEventHorizon_doc
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g) (M_ext : Set M) :
    Disjoint (futureEventHorizon g T_orient M_ext)
      (domainOfOuterCommunications g T_orient M_ext) := by
  rw [Set.disjoint_left]
  intro p hp hdoc
  have hint : interior (T_orient.chronologicalPast M_ext) = T_orient.chronologicalPast M_ext :=
    (T_orient.isOpen_chronologicalPast M_ext).interior_eq
  have hnot : p ∉ interior (T_orient.chronologicalPast M_ext) := hp.1.2
  rw [hint] at hnot
  exact hnot hdoc.2

/-- Achronality of the future event horizon `ℰ⁺ = ∂I⁻(M_ext) ∩ I⁺(M_ext)`. -/
theorem futureEventHorizon_achronal
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g) (M_ext : Set M)
    {p q : M} (hp : p ∈ futureEventHorizon g T_orient M_ext)
    (hq : q ∈ futureEventHorizon g T_orient M_ext) :
    ¬ T_orient.Chronological p q :=
  T_orient.frontier_chronologicalPast_achronal M_ext hp.1 hq.1

/-- **Horizon Frontier Fidelity Identity** (Chruściel–Lopes Costa–Heusler *Living Rev. Relativ.*
**15**:7 (2012), eqs. `(2.12)` and `(2.23)`):
`ℰ⁺ = ∂I⁻(M_ext) ∩ I⁺(M_ext)` coincides identically with `∂⟨⟨M_ext⟩⟩ ∩ I⁺(M_ext)`. -/
theorem futureEventHorizon_eq_frontier_doc
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g) (M_ext : Set M) :
    futureEventHorizon g T_orient M_ext =
      frontier (domainOfOuterCommunications g T_orient M_ext) ∩
        T_orient.chronologicalFuture M_ext := by
  set U : Set M := T_orient.chronologicalFuture M_ext
  set V : Set M := T_orient.chronologicalPast M_ext
  have hU : IsOpen U := T_orient.isOpen_chronologicalFuture M_ext
  have hV : IsOpen V := T_orient.isOpen_chronologicalPast M_ext
  have hUV : IsOpen (U ∩ V) := hU.inter hV
  change frontier V ∩ U = frontier (U ∩ V) ∩ U
  rw [frontier, frontier, hV.interior_eq, hUV.interior_eq]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨hp_clV, hp_notV⟩, hpU⟩
    refine ⟨⟨?_, fun hUVp => hp_notV hUVp.2⟩, hpU⟩
    rw [mem_closure_iff] at hp_clV ⊢
    intro W hW hpW
    rcases hp_clV (W ∩ U) (hW.inter hU) ⟨hpW, hpU⟩ with ⟨z, ⟨hzW, hzU⟩, hzV⟩
    exact ⟨z, hzW, hzU, hzV⟩
  · rintro ⟨⟨hp_clUV, hp_notUV⟩, hpU⟩
    exact ⟨⟨closure_mono Set.inter_subset_right hp_clUV, fun hpV => hp_notUV ⟨hpU, hpV⟩⟩, hpU⟩

private theorem smoothCurvePiece_restrict_isFutureCausal
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {p q : M} {c : SmoothCurvePiece 𝓘(ℝ, Vec4) p q} (hc : c.IsFutureCausal T_orient)
    {a b : ℝ} (ha : c.start ≤ a) (hb : b ≤ c.finish) (hab : a < b) :
    (c.restrict ha hb hab).IsFutureCausal T_orient :=
  fun t ht => hc t ⟨ha.trans ht.1, ht.2.trans hb⟩

private theorem causal_prefix_and_suffix_of_piece
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {p q : M} (c : SmoothCurvePiece 𝓘(ℝ, Vec4) p q) (hc : c.IsFutureCausal T_orient)
    {t : ℝ} (ht : t ∈ Icc c.start c.finish) :
    T_orient.Causal p (c.curve t) ∧ T_orient.Causal (c.curve t) q := by
  constructor
  · rcases eq_or_lt_of_le ht.1 with hEq | hlt
    · rw [← hEq, c.start_eq]
      exact Relation.ReflTransGen.refl
    · have hp1 : T_orient.CausalPiece (c.curve c.start) (c.curve t) :=
        ⟨c.restrict le_rfl ht.2 hlt, smoothCurvePiece_restrict_isFutureCausal hc le_rfl ht.2 hlt⟩
      rw [c.start_eq] at hp1
      exact Relation.ReflTransGen.single hp1
  · rcases eq_or_lt_of_le ht.2 with hEq | hlt
    · rw [hEq, c.finish_eq]
      exact Relation.ReflTransGen.refl
    · have hp2 : T_orient.CausalPiece (c.curve t) (c.curve c.finish) :=
        ⟨c.restrict ht.1 le_rfl hlt, smoothCurvePiece_restrict_isFutureCausal hc ht.1 le_rfl hlt⟩
      rw [c.finish_eq] at hp2
      exact Relation.ReflTransGen.single hp2

/-- **Causal Convexity of the Domain of Outer Communications `⟨⟨M_ext⟩⟩`**:
Every piecewise-smooth future-directed causal path in ambient `M` connecting two points
`p, q ∈ ⟨⟨M_ext⟩⟩` lies wholly inside `⟨⟨M_ext⟩⟩`. -/
theorem doc_causally_convex
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g) (M_ext : Set M)
    {p q : M} (hp : p ∈ domainOfOuterCommunications g T_orient M_ext)
    (hq : q ∈ domainOfOuterCommunications g T_orient M_ext) :
    Relation.TransGen (CausalPieceIn T_orient (domainOfOuterCommunications g T_orient M_ext)) p q ↔
      Relation.TransGen T_orient.CausalPiece p q := by
  set D : Set M := domainOfOuterCommunications g T_orient M_ext
  constructor
  · intro h
    clear hp hq
    induction h with
    | single hstep =>
        rcases hstep with ⟨c, hc, _⟩
        exact Relation.TransGen.single ⟨c, hc⟩
    | tail _ hstep ih =>
        rcases hstep with ⟨c, hc, _⟩
        exact ih.tail ⟨c, hc⟩
  · intro h
    have haux : ∀ {x y : M}, Relation.TransGen T_orient.CausalPiece x y →
        T_orient.Causal p x → T_orient.Causal y q →
          Relation.TransGen (CausalPieceIn T_orient D) x y := by
      intro x y hxy hpx hyq
      induction hxy with
      | single hstep =>
          rcases hstep with ⟨c, hc⟩
          refine Relation.TransGen.single ⟨c, hc, ?_⟩
          intro t ht
          obtain ⟨hxt, hty⟩ := causal_prefix_and_suffix_of_piece c hc ht
          have hpt : T_orient.Causal p (c.curve t) := hpx.trans hxt
          have htq : T_orient.Causal (c.curve t) q := hty.trans hyq
          rcases hp.1 with ⟨m_minus, hm_minus, hchron_minus⟩
          rcases hq.2 with ⟨m_plus, hm_plus, hchron_plus⟩
          exact ⟨⟨m_minus, hm_minus, hchron_minus.trans_causal hpt⟩,
            ⟨m_plus, hm_plus, htq.trans_chronological hchron_plus⟩⟩
      | @tail b d hxb hbd ih =>
          have hbc : T_orient.Causal b d := Relation.ReflTransGen.single hbd
          have hleft : Relation.TransGen (CausalPieceIn T_orient D) x b :=
            ih (hbc.trans hyq)
          have hxb_causal : T_orient.Causal x b := by
            clear ih hleft hyq hbd hbc
            induction hxb with
            | single hs => exact Relation.ReflTransGen.single hs
            | tail _ hs ih2 => exact Relation.ReflTransGen.tail ih2 hs
          rcases hbd with ⟨c, hc⟩
          refine hleft.tail ⟨c, hc, ?_⟩
          intro t ht
          obtain ⟨hbt, htd⟩ := causal_prefix_and_suffix_of_piece c hc ht
          have hpt : T_orient.Causal p (c.curve t) := (hpx.trans hxb_causal).trans hbt
          have htq : T_orient.Causal (c.curve t) q := htd.trans hyq
          rcases hp.1 with ⟨m_minus, hm_minus, hchron_minus⟩
          rcases hq.2 with ⟨m_plus, hm_plus, hchron_plus⟩
          exact ⟨⟨m_minus, hm_minus, hchron_minus.trans_causal hpt⟩,
            ⟨m_plus, hm_plus, htq.trans_chronological hchron_plus⟩⟩
    exact haux h Relation.ReflTransGen.refl Relation.ReflTransGen.refl

/-- **Ambient vs. DOC Acausality Equivalence**: for any subset `𝒮 ⊆ ⟨⟨M_ext⟩⟩`, acausality tested
against causal curves inside `⟨⟨M_ext⟩⟩` is equivalent to acausality in the full ambient spacetime
`M`. -/
theorem slice_acausal_iff_ambient_acausal
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g) (M_ext : Set M)
    {𝒮 : Set M} (h𝒮 : 𝒮 ⊆ domainOfOuterCommunications g T_orient M_ext) :
    (∀ p ∈ 𝒮, ∀ q ∈ 𝒮,
      ¬ Relation.TransGen
          (CausalPieceIn T_orient (domainOfOuterCommunications g T_orient M_ext)) p q) ↔
    (∀ p ∈ 𝒮, ∀ q ∈ 𝒮, ¬ Relation.TransGen T_orient.CausalPiece p q) := by
  constructor <;> intro h p hp q hq
  · rw [← doc_causally_convex g T_orient M_ext (h𝒮 hp) (h𝒮 hq)]
    exact h p hp q hq
  · rw [doc_causally_convex g T_orient M_ext (h𝒮 hp) (h𝒮 hq)]
    exact h p hp q hq
/-- Closedness of the slice boundary `∂𝒮 = closure 𝒮 \ 𝒮` for any `IsIPlusRegularSlice`,
derived from its manifold-with-boundary chart structure (`𝒮` is relatively open in `closure 𝒮`). -/
theorem IsIPlusRegularSlice.isClosed_sliceBoundary
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {R_end : ℝ} {M_ext : Set M} {Φ_end : Vec4 → M} {𝒮 : Set M}
    (hS : IsIPlusRegularSlice g T_orient R_end M_ext Φ_end 𝒮) :
    IsClosed (closure 𝒮 \ 𝒮) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have hp_cases : p ∉ closure 𝒮 ∨ p ∈ 𝒮 := by
    by_cases hcl : p ∈ closure 𝒮
    · right
      by_contra hnotS
      exact hp ⟨hcl, hnotS⟩
    · exact Or.inl hcl
  rcases hp_cases with hnot_cl | hpS
  · refine Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hnot_cl) ?_
    intro q hq hq_bd
    exact hq hq_bd.1
  · rcases hS.closure_manifold_with_boundary p (subset_closure hpS) with
      ⟨V, W, φ, _, hV_open, hpV, _, hφ_cont, _, _, _, _, _, hφ_int⟩
    have hpos : 0 < (φ p) 0 := (hφ_int p ⟨subset_closure hpS, hpV⟩).mp hpS
    let proj0 : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hcont_within : ContinuousWithinAt (fun q => (φ q) 0) (closure 𝒮 ∩ V) p :=
      (proj0.continuous.continuousAt.comp_continuousWithinAt (hφ_cont p ⟨subset_closure hpS, hpV⟩))
    have hev : ∀ᶠ q in 𝓝[closure 𝒮 ∩ V] p, 0 < (φ q) 0 :=
      hcont_within.eventually (isOpen_Ioi.mem_nhds hpos)
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev, hV_open.mem_nhds hpV] with q hq hqV hq_bd
    exact hq_bd.2 ((hφ_int q ⟨hq_bd.1, hqV⟩).mpr (hq ⟨hq_bd.1, hqV⟩))

/-- **Compactness of the Horizon Cross-Section `∂𝒮 = closure 𝒮 \ 𝒮`**:
Follows directly from `IsIPlusRegularSlice.isClosed_sliceBoundary` and
`end_containment_and_compact_interior`. -/
theorem IsIPlusRegularSlice.isCompact_sliceBoundary
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {R_end : ℝ} {M_ext : Set M} {Φ_end : Vec4 → M} {𝒮 : Set M}
    (hS : IsIPlusRegularSlice g T_orient R_end M_ext Φ_end 𝒮) :
    IsCompact (closure 𝒮 \ 𝒮) := by
  rcases hS.end_containment_and_compact_interior with ⟨R_slice, τ_slice, _, _, hend_sub, hK_compact⟩
  refine hK_compact.of_isClosed_subset hS.isClosed_sliceBoundary ?_
  intro p hp
  exact ⟨hp.1, fun hp_end => hp.2 (hend_sub hp_end)⟩

/-- Conjecture 3.4 weaker-boundary slice condition (Chruściel–Lopes Costa–Heusler *Living Rev.
Relativ.* **15**:7 (2012), Conjecture 3.4, p. 18, specialized to a single end with `∂𝒮 ≠ ∅`):
asks only `∂𝒮 = closure 𝒮 \ 𝒮 ⊆ M \ ⟨⟨M_ext⟩⟩` without assuming `∂𝒮 ⊆ ℰ⁺` or generator ruling. -/
structure IsWeakConjecture34Slice
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (R_end : ℝ) (M_ext : Set M) (Φ_end : Vec4 → M) (𝒮 : Set M) : Prop where
  slice_sub_doc : 𝒮 ⊆ domainOfOuterCommunications g T_orient M_ext
  slice_connected : IsConnected 𝒮
  slice_spacelike_hypersurface :
    ∀ p ∈ 𝒮,
      ∃ (U_p : Set M) (τ_p : M → ℝ),
        IsOpen U_p ∧
        U_p ⊆ domainOfOuterCommunications g T_orient M_ext ∧
        p ∈ U_p ∧
        ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) ∞ τ_p U_p ∧
        𝒮 ∩ U_p = {q ∈ U_p | τ_p q = 0} ∧
        ∀ q ∈ U_p, ∀ v : TangentSpace 𝓘(ℝ, Vec4) q,
          v ≠ 0 → g.FutureCausalAt (T_orient.field q) v →
            0 < mvfderiv 𝓘(ℝ, Vec4) τ_p q v
  slice_acausal :
    ∀ p ∈ 𝒮, ∀ q ∈ 𝒮, ¬ Relation.TransGen T_orient.CausalPiece p q
  closure_manifold_with_boundary :
    ∀ p ∈ closure 𝒮,
      ∃ (V : Set M) (W : Set Vec3) (φ : M → Vec3) (ψ : Vec3 → M),
        IsOpen V ∧ p ∈ V ∧ IsOpen W ∧
        ContinuousOn φ (closure 𝒮 ∩ V) ∧
        ContinuousOn ψ (W ∩ {u : Vec3 | 0 ≤ u 0}) ∧
        MapsTo φ (closure 𝒮 ∩ V) (W ∩ {u : Vec3 | 0 ≤ u 0}) ∧
        MapsTo ψ (W ∩ {u : Vec3 | 0 ≤ u 0}) (closure 𝒮 ∩ V) ∧
        (∀ q ∈ closure 𝒮 ∩ V, ψ (φ q) = q) ∧
        (∀ u ∈ W ∩ {u : Vec3 | 0 ≤ u 0}, φ (ψ u) = u) ∧
        (∀ q ∈ closure 𝒮 ∩ V, q ∈ 𝒮 ↔ 0 < (φ q) 0)
  end_containment_and_compact_interior :
    ∃ (R_slice : ℝ) (τ_slice : Vec3 → ℝ),
      R_end ≤ R_slice ∧
      ContDiffOn ℝ (⊤ : ℕ∞) τ_slice {u : Vec3 | R_slice < ‖u‖} ∧
      ({p : M | ∃ u : Vec3, R_slice < ‖u‖ ∧ p = Φ_end (spacetimePoint4 (τ_slice u) u)} ⊆ 𝒮) ∧
      IsCompact (closure 𝒮 \
        {p : M | ∃ u : Vec3, R_slice < ‖u‖ ∧ p = Φ_end (spacetimePoint4 (τ_slice u) u)})
  boundary_nonempty : (closure 𝒮 \ 𝒮).Nonempty
  boundary_disjoint_doc :
    closure 𝒮 \ 𝒮 ⊆ (domainOfOuterCommunications g T_orient M_ext)ᶜ

/-- Every `I⁺`-regular slice (`Definition 2.1`) satisfies Conjecture 3.4's weaker boundary
condition `∂𝒮 ⊆ M \ ⟨⟨M_ext⟩⟩` and ambient acausality. -/
theorem IsIPlusRegularSlice.toIsWeakConjecture34Slice
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {R_end : ℝ} {M_ext : Set M} {Φ_end : Vec4 → M} {𝒮 : Set M}
    (hS : IsIPlusRegularSlice g T_orient R_end M_ext Φ_end 𝒮) :
    IsWeakConjecture34Slice g T_orient R_end M_ext Φ_end 𝒮 where
  slice_sub_doc := hS.slice_sub_doc
  slice_connected := hS.slice_connected
  slice_spacelike_hypersurface := hS.slice_spacelike_hypersurface
  slice_acausal :=
    (slice_acausal_iff_ambient_acausal g T_orient M_ext hS.slice_sub_doc).mp hS.slice_acausal
  closure_manifold_with_boundary := hS.closure_manifold_with_boundary
  end_containment_and_compact_interior := hS.end_containment_and_compact_interior
  boundary_nonempty := hS.boundary_nonempty
  boundary_disjoint_doc := fun _ hp hdoc =>
    Set.disjoint_left.mp (disjoint_futureEventHorizon_doc g T_orient M_ext)
      (hS.boundary_sub_future_horizon hp) hdoc

/-- Weaker-boundary single-end non-empty-boundary pure-vacuum counterpart of
`SmoothStationaryVacuumBlackHole4` matching Conjecture 3.4 (`arXiv:1205.6112`, p. 18), replacing
Definition 2.1 `I⁺`-regularity (`IsIPlusRegularSlice`) with `IsWeakConjecture34Slice`
(`∂𝒮 ⊆ M \ ⟨⟨M_ext⟩⟩`). -/
structure SmoothWeakConjecture34VacuumBlackHole4
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) where
  connected_spacetime : ConnectedSpace M
  vacuum : g.IsVacuum
  T_smooth :
    ContMDiff 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4).prod 𝓘(ℝ, Vec4)) ∞
      (fun p : M => Bundle.TotalSpace.mk' Vec4 p (T p))
  T_killing : g.toPseudoRiemannianMetric.IsIntrinsicKillingOn T Set.univ
  Φ_T_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Vec4)) 𝓘(ℝ, Vec4) ∞ (Function.uncurry Φ_T)
  Φ_T_zero : ∀ p : M, Φ_T 0 p = p
  Φ_T_add : ∀ (s₁ s₂ : ℝ) (p : M), Φ_T (s₁ + s₂) p = Φ_T s₁ (Φ_T s₂ p)
  Φ_T_velocity :
    ∀ p : M, curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => Φ_T s p) 0 = T p
  Φ_T_isometry :
    ∀ (s : ℝ) (p : M) (u v : TangentSpace 𝓘(ℝ, Vec4) p),
      g.form (Φ_T s p)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p u)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p v) = g.form p u v
  R_end : ℝ
  R_end_pos : 0 < R_end
  M_ext : Set M
  M_ext_open : IsOpen M_ext
  Φ_end : Vec4 → M
  Φ_end_inv : M → Vec4
  Φ_end_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ Φ_end (outerEndCylinder4 R_end)
  Φ_end_inv_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ Φ_end_inv M_ext
  Φ_end_maps : MapsTo Φ_end (outerEndCylinder4 R_end) M_ext
  Φ_end_inv_maps : MapsTo Φ_end_inv M_ext (outerEndCylinder4 R_end)
  Φ_end_left_inv : ∀ x ∈ outerEndCylinder4 R_end, Φ_end_inv (Φ_end x) = x
  Φ_end_right_inv : ∀ p ∈ M_ext, Φ_end (Φ_end_inv p) = p
  Φ_end_equivariant_T :
    ∀ (s : ℝ), ∀ x ∈ outerEndCylinder4 R_end,
      Φ_end (spacetimePoint4 (x 0 + s) (spatialProj4 x)) = Φ_T s (Φ_end x)
  T_timelike_on_end :
    ∀ p ∈ M_ext,
      g.form p (T p) (T p) < 0 ∧
      g.form p (T_orient.field p) (T p) < 0
  C_af : ℝ
  C_af_pos : 0 < C_af
  asymptotic_flatness_decay :
    let g_end : Vec4 → Fin 4 → Fin 4 → ℝ := fun z μ ν =>
      g.form (Φ_end z)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) Φ_end z (basisVec4 μ))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) Φ_end z (basisVec4 ν))
    ∀ x ∈ outerEndCylinder4 R_end,
      let r : ℝ := ‖spatialProj4 x‖
      (∀ μ ν : Fin 4, |g_end x μ ν - minkowskiMat4 μ ν| ≤ C_af / r) ∧
      (∀ (k : Fin 3) (μ ν : Fin 4),
        |pderiv4 k.succ (fun z => g_end z μ ν) x| ≤ C_af / r ^ 2) ∧
      (∀ (j k : Fin 3) (μ ν : Fin 4),
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν)) x| ≤ C_af / r ^ 3) ∧
      (∀ (i j k : Fin 3) (μ ν : Fin 4),
        |pderiv4 i.succ (pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν))) x| ≤
          C_af / r ^ 4)
  doc_globally_hyperbolic :
    IsGloballyHyperbolicDomain g T_orient
      (domainOfOuterCommunications g T_orient M_ext)
  weak_conjecture34_slice :
    ∃ 𝒮 : Set M, IsWeakConjecture34Slice g T_orient R_end M_ext Φ_end 𝒮

/-- Every `I⁺`-regular `SmoothStationaryVacuumBlackHole4` satisfies the weaker-boundary Conjecture
3.4 structure `SmoothWeakConjecture34VacuumBlackHole4`. -/
def SmoothStationaryVacuumBlackHole4.toSmoothWeakConjecture34VacuumBlackHole4
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T) :
    SmoothWeakConjecture34VacuumBlackHole4 M g T_orient T Φ_T where
  connected_spacetime := hBH.connected_spacetime
  vacuum := hBH.vacuum
  T_smooth := hBH.T_smooth
  T_killing := hBH.T_killing
  Φ_T_smooth := hBH.Φ_T_smooth
  Φ_T_zero := hBH.Φ_T_zero
  Φ_T_add := hBH.Φ_T_add
  Φ_T_velocity := hBH.Φ_T_velocity
  Φ_T_isometry := hBH.Φ_T_isometry
  R_end := hBH.R_end
  R_end_pos := hBH.R_end_pos
  M_ext := hBH.M_ext
  M_ext_open := hBH.M_ext_open
  Φ_end := hBH.Φ_end
  Φ_end_inv := hBH.Φ_end_inv
  Φ_end_smooth := hBH.Φ_end_smooth
  Φ_end_inv_smooth := hBH.Φ_end_inv_smooth
  Φ_end_maps := hBH.Φ_end_maps
  Φ_end_inv_maps := hBH.Φ_end_inv_maps
  Φ_end_left_inv := hBH.Φ_end_left_inv
  Φ_end_right_inv := hBH.Φ_end_right_inv
  Φ_end_equivariant_T := hBH.Φ_end_equivariant_T
  T_timelike_on_end := hBH.T_timelike_on_end
  C_af := hBH.C_af
  C_af_pos := hBH.C_af_pos
  asymptotic_flatness_decay := hBH.asymptotic_flatness_decay
  doc_globally_hyperbolic := hBH.doc_globally_hyperbolic
  weak_conjecture34_slice :=
    let ⟨𝒮, h𝒮⟩ := hBH.iplus_regular_slice
    ⟨𝒮, h𝒮.toIsWeakConjecture34Slice⟩

/-- Single-end, non-empty-boundary, pure-vacuum formulation of Conjecture 3.4
(Chruściel–Lopes Costa–Heusler *Living Rev. Relativ.* **15**:7 (2012), p. 18), assuming only
`∂𝒮 ⊆ M \ ⟨⟨M_ext⟩⟩` (`IsWeakConjecture34Slice`) rather than `Definition 2.1` `I⁺`-regularity. -/
def WeakConjecture34BlackHoleUniqueness : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M)
    (hBH : SmoothWeakConjecture34VacuumBlackHole4 M g T_orient T Φ_T),
    ∃ M_mass a_spin : ℝ,
      Nonempty (IsStationaryKerrExteriorIsometry4 g T_orient Φ_T
        (domainOfOuterCommunications g T_orient hBH.M_ext) M_mass a_spin)

/-- Conjecture 3.4's weaker-boundary pure-vacuum uniqueness (`WeakConjecture34BlackHoleUniqueness`)
immediately implies the `I⁺`-regular uniqueness conjecture
`Claim.smooth_stationary_vacuum_black_hole_uniqueness`. -/
theorem claim_of_weakConjecture34BlackHoleUniqueness
    (hWeak : WeakConjecture34BlackHoleUniqueness) :
    Claim.smooth_stationary_vacuum_black_hole_uniqueness :=
  fun M _ _ _ _ _ g T_orient T Φ_T hBH =>
    hWeak M g T_orient T Φ_T hBH.toSmoothWeakConjecture34VacuumBlackHole4

/-- Canonical spin-sign normalization `0 ≤ a_spin ≤ M_mass` for any global stationary Kerr exterior
isometry on `⟨⟨M_ext⟩⟩`, obtained via `IsStationaryKerrExteriorIsometry4.negSpin`. -/
theorem canonical_nonneg_spin_isometry_on_doc
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (Φ_T : ℝ → M → M) (M_ext : Set M) {M_mass a_spin : ℝ}
    (iso : IsStationaryKerrExteriorIsometry4 g T_orient Φ_T
      (domainOfOuterCommunications g T_orient M_ext) M_mass a_spin) :
    ∃ a_nonneg : ℝ,
      0 ≤ a_nonneg ∧ a_nonneg ≤ M_mass ∧
      Nonempty (IsStationaryKerrExteriorIsometry4 g T_orient Φ_T
        (domainOfOuterCommunications g T_orient M_ext) M_mass a_nonneg) := by
  by_cases ha : 0 ≤ a_spin
  · exact ⟨a_spin, ha, by simpa [abs_of_nonneg ha] using iso.spin_le_mass, ⟨iso⟩⟩
  · have ha' : a_spin < 0 := lt_of_not_ge ha
    have ha_pos : 0 ≤ -a_spin := by linarith
    refine ⟨-a_spin, ha_pos, by simpa [abs_of_neg ha'] using iso.spin_le_mass,
      ⟨iso.negSpin (isOpen_domainOfOuterCommunications g T_orient M_ext)⟩⟩

/-- Every `TruthMines.Core` smooth future-timelike curve on `J` is an `IsFutureCausalCurveOn`. -/
theorem isFutureCausalCurveOn_of_isFutureTimelikeCurveOn
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    {J : Set ℝ} {γ : ℝ → M} (h : T_orient.IsFutureTimelikeCurveOn J γ) :
    IsFutureCausalCurveOn g T_orient J γ := by
  refine ⟨h.1, fun t ht => ?_⟩
  obtain ⟨htime, horient⟩ := h.2 t ht
  refine ⟨?_, ⟨htime.le, horient.le⟩⟩
  intro hzero
  simp [hzero] at htime

/-- Every level set `{p ∈ D | τ_cauchy p = c}` of a Bernal–Sánchez Cauchy temporal function on an
open domain `D ⊆ M` satisfies `TruthMines.Core`'s `TimeOrientation.IsCauchyOn`. -/
theorem bernal_sanchez_level_set_isCauchyOn
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    {D : Set M} (hD_open : IsOpen D)
    {τ_cauchy : M → ℝ}
    (hτ_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) ∞ τ_cauchy D)
    (hτ_pos : ∀ p ∈ D, ∀ v : TangentSpace 𝓘(ℝ, Vec4) p,
      v ≠ 0 → g.FutureCausalAt (T_orient.field p) v →
        0 < mvfderiv 𝓘(ℝ, Vec4) τ_cauchy p v)
    (hτ_surj : ∀ (J : Set ℝ), J.Nonempty → IsOpen J → OrdConnected J →
      ∀ γ : ℝ → M,
        IsFutureCausalCurveOn g T_orient J γ →
        MapsTo γ J D →
        EndpointFreeOn γ J D →
        τ_cauchy '' (γ '' J) = Set.univ)
    (c : ℝ) :
    T_orient.IsCauchyOn {p ∈ D | τ_cauchy p = c} D := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro J nj oj ord γ fut into free
  have hcausal : IsFutureCausalCurveOn g T_orient J γ :=
    isFutureCausalCurveOn_of_isFutureTimelikeCurveOn g T_orient fut
  have hsurj := hτ_surj J nj oj ord γ hcausal into free
  have hc_mem : c ∈ τ_cauchy '' (γ '' J) := by
    rw [hsurj]
    exact Set.mem_univ c
  rcases hc_mem with ⟨_, ⟨r, hrJ, rfl⟩, hrc⟩
  have hderiv : ∀ s ∈ J,
      HasDerivAt (τ_cauchy ∘ γ)
        (mvfderiv 𝓘(ℝ, Vec4) τ_cauchy (γ s) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s)) s := by
    intro s hs
    exact chart_curve_hasDerivAt
      (hτ_smooth.contMDiffAt (hD_open.mem_nhds (into hs)))
      (fut.1.contMDiffAt (oj.mem_nhds hs))
  have hmono : StrictMonoOn (τ_cauchy ∘ γ) J := by
    apply strictMonoOn_of_deriv_pos (convex_iff_ordConnected.mpr ord)
    · intro s hs
      exact (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs
      have hsJ : s ∈ J := interior_subset hs
      rw [(hderiv s hsJ).deriv]
      exact hτ_pos (γ s) (into hsJ) _ (hcausal.2 s hsJ).1 (hcausal.2 s hsJ).2
  refine ⟨r, ⟨hrJ, into hrJ, hrc⟩, ?_⟩
  rintro s ⟨hsJ, _, hsc⟩
  exact hmono.injOn hsJ hrJ (hsc.trans hrc.symm)

/-- No chronological self-precedence `p ≪ p` can occur inside a globally hyperbolic open domain
`D`. -/
theorem not_chronological_self_in_globallyHyperbolicDomain
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    {D : Set M} (hD_open : IsOpen D) (hgh : IsGloballyHyperbolicDomain g T_orient D)
    {p : M} (_hp : p ∈ D) (hloop : Relation.TransGen (CausalPieceIn T_orient D) p p) :
    False := by
  rcases hgh with ⟨τ_cauchy, hτ_smooth, hτ_pos, _⟩
  have hinc : ∀ {x y : M}, Relation.TransGen (CausalPieceIn T_orient D) x y →
      τ_cauchy x < τ_cauchy y := by
    intro x y hxy
    induction hxy with
    | single hstep =>
        rcases hstep with ⟨c, hc, hmaps⟩
        have hderiv : ∀ s ∈ Icc c.start c.finish,
            HasDerivAt (τ_cauchy ∘ c.curve)
              (mvfderiv 𝓘(ℝ, Vec4) τ_cauchy (c.curve s)
                (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve s)) s := fun s hs =>
          chart_curve_hasDerivAt
            (hτ_smooth.contMDiffAt (hD_open.mem_nhds (hmaps hs)))
            (c.smooth s hs)
        have hmono : StrictMonoOn (τ_cauchy ∘ c.curve) (Icc c.start c.finish) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc c.start c.finish)
          · intro s hs
            exact (hderiv s hs).continuousAt.continuousWithinAt
          · intro s hs
            have hsI : s ∈ Icc c.start c.finish := interior_subset hs
            rw [(hderiv s hsI).deriv]
            exact hτ_pos (c.curve s) (hmaps hsI) _ (hc s hsI).2 (hc s hsI).1
        have hlt := hmono ⟨le_rfl, c.ordered.le⟩ ⟨c.ordered.le, le_rfl⟩ c.ordered
        simpa only [Function.comp_apply, c.start_eq, c.finish_eq] using hlt
    | @tail b d _ hstep ih =>
        have h2 : τ_cauchy b < τ_cauchy d := by
          rcases hstep with ⟨c, hc, hmaps⟩
          have hderiv : ∀ s ∈ Icc c.start c.finish,
              HasDerivAt (τ_cauchy ∘ c.curve)
                (mvfderiv 𝓘(ℝ, Vec4) τ_cauchy (c.curve s)
                  (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve s)) s := fun s hs =>
            chart_curve_hasDerivAt
              (hτ_smooth.contMDiffAt (hD_open.mem_nhds (hmaps hs)))
              (c.smooth s hs)
          have hmono : StrictMonoOn (τ_cauchy ∘ c.curve) (Icc c.start c.finish) := by
            apply strictMonoOn_of_deriv_pos (convex_Icc c.start c.finish)
            · intro s hs
              exact (hderiv s hs).continuousAt.continuousWithinAt
            · intro s hs
              have hsI : s ∈ Icc c.start c.finish := interior_subset hs
              rw [(hderiv s hsI).deriv]
              exact hτ_pos (c.curve s) (hmaps hsI) _ (hc s hsI).2 (hc s hsI).1
          have hlt := hmono ⟨le_rfl, c.ordered.le⟩ ⟨c.ordered.le, le_rfl⟩ c.ordered
          simpa only [Function.comp_apply, c.start_eq, c.finish_eq] using hlt
        exact lt_trans ih h2
  exact lt_irrefl (τ_cauchy p) (hinc hloop)

/-- No inextendible future causal curve in a globally hyperbolic open domain `D` can remain inside a
spacetime-compact subset `K ⊆ D`. Consequently, genuine Orthogonal Non-Trapping (`NT`) is a
property of the stationary orbit quotient `D / Φ_T` (formulated on `Φ_T`-invariant cylinders over
compact `K ⊆ D`), not of spacetime-compact subsets of `D`. -/
theorem not_mapsTo_compact_of_inextendible_future_causal
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    {D : Set M} (hgh : IsGloballyHyperbolicDomain g T_orient D)
    {J : Set ℝ} (nj : J.Nonempty) (oj : IsOpen J) (ord : OrdConnected J)
    {γ : ℝ → M} (hcausal : IsFutureCausalCurveOn g T_orient J γ)
    (into : MapsTo γ J D) (free : EndpointFreeOn γ J D)
    {K : Set M} (hK_compact : IsCompact K) (hKD : K ⊆ D) :
    ¬ MapsTo γ J K := by
  intro hγK
  rcases hgh with ⟨τ_cauchy, hτ_smooth, _, hτ_surj⟩
  have hsurj := hτ_surj J nj oj ord γ hcausal into free
  have hτK_compact : IsCompact (τ_cauchy '' K) :=
    hK_compact.image_of_continuousOn (hτ_smooth.continuousOn.mono hKD)
  rcases nj with ⟨_, _⟩
  have hBdd : BddAbove (τ_cauchy '' K) := hτK_compact.bddAbove
  rcases hBdd with ⟨B, hB⟩
  have hmem : B + 1 ∈ τ_cauchy '' (γ '' J) := by
    rw [hsurj]
    exact Set.mem_univ (B + 1)
  rcases hmem with ⟨_, ⟨t, htJ, rfl⟩, hBt⟩
  have hle : τ_cauchy (γ t) ≤ B := hB ⟨γ t, hγK htJ, rfl⟩
  linarith
/-! ## 2. Stationary Flow Causality, Properness, and Non-Vanishing of `T` on `⟨⟨M_ext⟩⟩` -/

theorem spacetimePoint4_spatialProj4 (t : ℝ) (u : Vec3) :
    spatialProj4 (spacetimePoint4 t u) = u := by
  ext i
  fin_cases i <;> rfl

theorem isOpen_outerEndCylinder4 (R : ℝ) :
    IsOpen (outerEndCylinder4 R) := by
  let L : Vec4 →ₗ[ℝ] Vec3 :=
    { toFun := spatialProj4
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }
  have hproj : Continuous spatialProj4 := L.continuous_of_finiteDimensional
  exact isOpen_lt continuous_const hproj.norm

theorem spacetimePoint4_time_shift_eq (s : ℝ) (x : Vec4) :
    spacetimePoint4 (x 0 + s) (spatialProj4 x) = x + s • basisVec4 0 := by
  ext i
  fin_cases i
  · simp [spacetimePoint4_zero, basisVec4_apply]
  · change x 1 = (x + s • basisVec4 0) 1
    simp [basisVec4_apply]
  · change x 2 = (x + s • basisVec4 0) 2
    simp [basisVec4_apply]
  · change x 3 = (x + s • basisVec4 0) 3
    simp [basisVec4_apply]

/-- Smoothness of `Φ_T s : M → M` for each fixed flow parameter `s : ℝ`. -/
theorem SmoothStationaryVacuumBlackHole4.Φ_T_smooth_at
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T) (s : ℝ) :
    ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (Φ_T s) :=
  hBH.Φ_T_smooth.comp (contMDiff_const.prodMk contMDiff_id)

/-- Smoothness of the `Φ_T`-orbit `s ↦ Φ_T s p` through any point `p : M`. -/
theorem SmoothStationaryVacuumBlackHole4.Φ_T_orbit_smooth
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T) (p : M) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ (fun s => Φ_T s p) :=
  hBH.Φ_T_smooth.comp (contMDiff_id.prodMk contMDiff_const)

/-- Velocity of `s ↦ Φ_T s p` at arbitrary parameter `t : ℝ` equals `T (Φ_T t p)`. -/
theorem SmoothStationaryVacuumBlackHole4.Φ_T_velocity_at
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T) (p : M) (t : ℝ) :
    curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => Φ_T s p) t = T (Φ_T t p) := by
  let q : M := Φ_T t p
  let c := chartAt Vec4 q
  have hc_mem : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M := IsManifold.chart_mem_maximalAtlas q
  have hq_src : q ∈ c.source := mem_chart_source Vec4 q
  let γ₁ : ℝ → M := fun s => Φ_T s p
  let γ₂ : ℝ → M := fun h => Φ_T h q
  have hd₁ : HasDerivAt (c ∘ γ₁)
      (mvfderiv 𝓘(ℝ, Vec4) c q (curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁ t)) t :=
    chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc_mem hq_src)
      ((hBH.Φ_T_orbit_smooth p) t)
  let σ : ℝ → ℝ := fun h => t + h
  have hσ_hd : HasDerivAt σ 1 0 := by
    simpa [σ] using (hasDerivAt_id (0 : ℝ)).const_add t
  have hd₁_at_σ0 : HasDerivAt (c ∘ γ₁)
      (mvfderiv 𝓘(ℝ, Vec4) c q (curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁ t)) (σ 0) := by
    simpa [σ, add_zero] using hd₁
  have hd_comp : HasDerivAt ((c ∘ γ₁) ∘ σ)
      (mvfderiv 𝓘(ℝ, Vec4) c q (curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁ t)) 0 := by
    simpa [one_smul] using hd₁_at_σ0.scomp (0 : ℝ) hσ_hd
  have hfun_eq : ((c ∘ γ₁) ∘ σ) = c ∘ γ₂ := by
    funext h
    change c (Φ_T (t + h) p) = c (Φ_T h (Φ_T t p))
    rw [add_comm t h, hBH.Φ_T_add]
  rw [hfun_eq] at hd_comp
  have h0 : γ₂ 0 = q := hBH.Φ_T_zero q
  have hq_src0 : γ₂ 0 ∈ c.source := by rw [h0]; exact hq_src
  have hd₂ : HasDerivAt (c ∘ γ₂) (mvfderiv 𝓘(ℝ, Vec4) c q (T q)) 0 := by
    have hd := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc_mem hq_src0)
      ((hBH.Φ_T_orbit_smooth q) 0)
    have hv0 : curveVelocity (I := 𝓘(ℝ, Vec4)) γ₂ 0 = T q := hBH.Φ_T_velocity q
    revert hd
    rw [h0]
    intro hd
    rwa [hv0] at hd
  have hmv_eq : mvfderiv 𝓘(ℝ, Vec4) c q (curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁ t) =
      mvfderiv 𝓘(ℝ, Vec4) c q (T q) :=
    hd_comp.unique hd₂
  obtain ⟨e, he⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc_mem hq_src
  apply e.injective
  change (e : TangentSpace 𝓘(ℝ, Vec4) q →L[ℝ] Vec4) _ =
    (e : TangentSpace 𝓘(ℝ, Vec4) q →L[ℝ] Vec4) _
  rw [he]
  exact hmv_eq

/-- `Φ_T`-invariance of the stationary Killing field `T`: `d(Φ_T s)_p (T p) = T (Φ_T s p)`. -/
theorem SmoothStationaryVacuumBlackHole4.pushforward_Φ_T_eq_T
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T) (s : ℝ) (p : M) :
    mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p (T p) = T (Φ_T s p) := by
  have horb_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) (fun h => Φ_T h p) 0 :=
    ((hBH.Φ_T_orbit_smooth p) 0).mdifferentiableAt (by simp)
  have hΦ_mdiff : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) (Φ_T 0 p) :=
    ((hBH.Φ_T_smooth_at s) (Φ_T 0 p)).mdifferentiableAt (by simp)
  have hchain : curveVelocity (I := 𝓘(ℝ, Vec4)) ((Φ_T s) ∘ (fun h => Φ_T h p)) 0 =
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) (Φ_T 0 p)
        (curveVelocity (I := 𝓘(ℝ, Vec4)) (fun h => Φ_T h p) 0) :=
    mfderiv_comp_apply 0 hΦ_mdiff horb_mdiff (1 : ℝ)
  have h0 : Φ_T 0 p = p := hBH.Φ_T_zero p
  have hv0 : curveVelocity (I := 𝓘(ℝ, Vec4)) (fun h => Φ_T h p) 0 = T p := hBH.Φ_T_velocity p
  have hrhs : curveVelocity (I := 𝓘(ℝ, Vec4)) ((Φ_T s) ∘ (fun h => Φ_T h p)) 0 =
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p (T p) := by
    rw [hchain]
    revert hchain
    rw [h0]
    intro hchain
    rw [hv0]
  let q : M := Φ_T s p
  let c := chartAt Vec4 q
  have hc_mem : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M := IsManifold.chart_mem_maximalAtlas q
  have hq_src : q ∈ c.source := mem_chart_source Vec4 q
  let γ_comp : ℝ → M := (Φ_T s) ∘ (fun h => Φ_T h p)
  have hγ_comp0 : γ_comp 0 = q := by
    change Φ_T s (Φ_T 0 p) = Φ_T s p
    rw [h0]
  have hγ_comp_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ_comp :=
    (hBH.Φ_T_smooth_at s).comp (hBH.Φ_T_orbit_smooth p)
  have hd_lhs : HasDerivAt (c ∘ γ_comp)
      (mvfderiv 𝓘(ℝ, Vec4) c q (curveVelocity (I := 𝓘(ℝ, Vec4)) γ_comp 0)) 0 := by
    have hsrc0 : γ_comp 0 ∈ c.source := by rw [hγ_comp0]; exact hq_src
    have hd := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc_mem hsrc0)
      (hγ_comp_smooth 0)
    revert hd
    rw [hγ_comp0]
    intro hd
    exact hd
  let σ : ℝ → ℝ := fun h => s + h
  have hσ_hd : HasDerivAt σ 1 0 := by
    simpa [σ] using (hasDerivAt_id (0 : ℝ)).const_add s
  have hd_orb : HasDerivAt (c ∘ (fun t => Φ_T t p))
      (mvfderiv 𝓘(ℝ, Vec4) c q (T q)) (σ 0) := by
    have hd := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc_mem hq_src)
      ((hBH.Φ_T_orbit_smooth p) s)
    rw [hBH.Φ_T_velocity_at p s] at hd
    have hσ0 : σ 0 = s := add_zero s
    rw [hσ0]
    exact hd
  have hd_rhs : HasDerivAt (c ∘ γ_comp) (mvfderiv 𝓘(ℝ, Vec4) c q (T q)) 0 := by
    have hcomp_eq : ((c ∘ (fun t => Φ_T t p)) ∘ σ) = c ∘ γ_comp := by
      funext h
      change c (Φ_T (s + h) p) = c (Φ_T s (Φ_T h p))
      rw [hBH.Φ_T_add]
    rw [← hcomp_eq]
    simpa [one_smul] using hd_orb.scomp (0 : ℝ) hσ_hd
  have hmv_eq : mvfderiv 𝓘(ℝ, Vec4) c q (curveVelocity (I := 𝓘(ℝ, Vec4)) γ_comp 0) =
      mvfderiv 𝓘(ℝ, Vec4) c q (T q) :=
    hd_lhs.unique hd_rhs
  obtain ⟨e, he⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc_mem hq_src
  have hlhs : curveVelocity (I := 𝓘(ℝ, Vec4)) γ_comp 0 = T q := by
    apply e.injective
    change (e : TangentSpace 𝓘(ℝ, Vec4) q →L[ℝ] Vec4) _ =
      (e : TangentSpace 𝓘(ℝ, Vec4) q →L[ℝ] Vec4) _
    rw [he]
    exact hmv_eq
  exact hrhs.symm.trans hlhs

/-- Stationary invariance of `M_ext`: `Φ_T s` maps `M_ext` into `M_ext` for every `s : ℝ`. -/
theorem SmoothStationaryVacuumBlackHole4.Φ_T_mapsTo_end
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T) (s : ℝ) :
    MapsTo (Φ_T s) hBH.M_ext hBH.M_ext := by
  intro m hm
  let x : Vec4 := hBH.Φ_end_inv m
  have hx : x ∈ outerEndCylinder4 hBH.R_end := hBH.Φ_end_inv_maps hm
  have hm_eq : hBH.Φ_end x = m := hBH.Φ_end_right_inv m hm
  rw [← hm_eq, ← hBH.Φ_end_equivariant_T s x hx]
  refine hBH.Φ_end_maps ?_
  change hBH.R_end < ‖spatialProj4 (spacetimePoint4 (x 0 + s) (spatialProj4 x))‖
  rw [spacetimePoint4_spatialProj4]
  exact hx

/-- Every `Φ_T`-orbit through `m ∈ M_ext` is a global smooth future-timelike curve. -/
theorem SmoothStationaryVacuumBlackHole4.Φ_T_orbit_futureTimelike_on_end
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
    {m : M} (hm : m ∈ hBH.M_ext) :
    T_orient.IsFutureTimelikeCurveOn Set.univ (fun s => Φ_T s m) := by
  refine ⟨(hBH.Φ_T_orbit_smooth m).contMDiffOn, fun s _ => ?_⟩
  rw [hBH.Φ_T_velocity_at m s]
  exact hBH.T_timelike_on_end (Φ_T s m) (hBH.Φ_T_mapsTo_end s hm)

/--Chronological monotonicity along `Φ_T`-orbits in `M_ext`: whenever `m ∈ M_ext` and `a < b`,
`Φ_T a m ≪ Φ_T b m`. -/
theorem SmoothStationaryVacuumBlackHole4.chronological_Φ_T_on_end
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
    {m : M} (hm : m ∈ hBH.M_ext) {a b : ℝ} (hab : a < b) :
    T_orient.Chronological (Φ_T a m) (Φ_T b m) := by
  let c : SmoothCurvePiece 𝓘(ℝ, Vec4) (Φ_T a m) (Φ_T b m) :=
    { start := a
      finish := b
      ordered := hab
      curve := fun s => Φ_T s m
      start_eq := rfl
      finish_eq := rfl
      smooth := fun t _ => hBH.Φ_T_orbit_smooth m t }
  have hc : c.IsFutureTimelike T_orient :=
    (hBH.Φ_T_orbit_futureTimelike_on_end hm).mono (Set.subset_univ _)
  exact TimeOrientation.TimelikePiece.chronological ⟨c, hc⟩

/-- **Asymptotic End Containment in `⟨⟨M_ext⟩⟩`** (Chruściel–Lopes Costa–Heusler *Living Rev.
Relativ.* **15**:7 (2012), §2.4, Figure 1): `M_ext ⊆ I⁺(M_ext) ∩ I⁻(M_ext) = ⟨⟨M_ext⟩⟩`. -/
theorem SmoothStationaryVacuumBlackHole4.end_subset_doc
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T) :
    hBH.M_ext ⊆ domainOfOuterCommunications g T_orient hBH.M_ext := by
  intro m hm
  have h0 : Φ_T 0 m = m := hBH.Φ_T_zero m
  have h_past : T_orient.Chronological (Φ_T (-1) m) m := by
    simpa [h0] using hBH.chronological_Φ_T_on_end hm (show (-1 : ℝ) < 0 by norm_num)
  have h_fut : T_orient.Chronological m (Φ_T 1 m) := by
    simpa [h0] using hBH.chronological_Φ_T_on_end hm (show (0 : ℝ) < 1 by norm_num)
  exact ⟨⟨Φ_T (-1) m, hBH.Φ_T_mapsTo_end (-1) hm, h_past⟩,
    ⟨Φ_T 1 m, hBH.Φ_T_mapsTo_end 1 hm, h_fut⟩⟩
/-- For every `s : ℝ` and `q : M`, the isometric pushforward `d(Φ_T s)_q` preserves the future
time orientation `T_orient` (`g(T_orient(Φ_T s q), d(Φ_T s)_q(T_orient q)) < 0`). -/
theorem SmoothStationaryVacuumBlackHole4.Φ_T_preserves_timeOrientation
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T) (s : ℝ) (q : M) :
    g.form (Φ_T s q) (T_orient.field (Φ_T s q))
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) q (T_orient.field q)) < 0 := by
  have : ConnectedSpace M := hBH.connected_spacetime
  let f : M → ℝ := fun x =>
    g.form (Φ_T s x) (T_orient.field (Φ_T s x))
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) x (T_orient.field x))
  have hΦ_smooth : ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (Φ_T s) := hBH.Φ_T_smooth_at s
  have hcont_base : Continuous (Φ_T s) := hΦ_smooth.continuous
  have hcont_v : Continuous (fun x : M =>
      Bundle.TotalSpace.mk' Vec4 (Φ_T s x) (T_orient.field (Φ_T s x))) :=
    T_orient.continuous.comp hcont_base
  have hcont_w : Continuous (fun x : M =>
      Bundle.TotalSpace.mk' Vec4 (Φ_T s x)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) x (T_orient.field x))) :=
    (hΦ_smooth.continuous_tangentMap (by simp)).comp T_orient.continuous
  have hf_cont : Continuous f :=
    g.toPseudoRiemannianMetric.continuous_pair hcont_base hcont_v hcont_w
  have hf_ne : ∀ x : M, f x ≠ 0 := by
    intro x hzero
    let w : TangentSpace 𝓘(ℝ, Vec4) (Φ_T s x) :=
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) x (T_orient.field x)
    have hw_sq : g.form (Φ_T s x) w w < 0 := by
      dsimp only [w]
      rw [hBH.Φ_T_isometry s x (T_orient.field x) (T_orient.field x)]
      exact T_orient.timelike x
    have hw_ne : w ≠ 0 := by
      intro hw0
      simp [hw0] at hw_sq
    have hpos : 0 < g.form (Φ_T s x) w w :=
      ObserverFrame.positive_perpendicular g (T_orient.timelike (Φ_T s x)) hw_ne hzero
    linarith
  let x₀ : Vec4 := spacetimePoint4 0
    ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![hBH.R_end + 1, 0, 0])
  have hx₀ : x₀ ∈ outerEndCylinder4 hBH.R_end := by
    change hBH.R_end < ‖spatialProj4 x₀‖
    have hnorm_sq : ‖spatialProj4 x₀‖ ^ 2 = (hBH.R_end + 1) ^ 2 := by
      rw [spacetimePoint4_spatialProj4]
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    have hpos : 0 < hBH.R_end + 1 := by linarith [hBH.R_end_pos]
    have hn : ‖spatialProj4 x₀‖ = hBH.R_end + 1 := by
      nlinarith [norm_nonneg (spatialProj4 x₀)]
    linarith
  let m₀ : M := hBH.Φ_end x₀
  have hm₀ : m₀ ∈ hBH.M_ext := hBH.Φ_end_maps hx₀
  have hm₀_s : Φ_T s m₀ ∈ hBH.M_ext := hBH.Φ_T_mapsTo_end s hm₀
  have hf_m₀ : f m₀ < 0 := by
    obtain ⟨hT_sq_s, hT_or_s⟩ := hBH.T_timelike_on_end (Φ_T s m₀) hm₀_s
    obtain ⟨_, hT_or_0⟩ := hBH.T_timelike_on_end m₀ hm₀
    let w₀ : TangentSpace 𝓘(ℝ, Vec4) (Φ_T s m₀) :=
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) m₀ (T_orient.field m₀)
    have hw₀_sq : g.form (Φ_T s m₀) w₀ w₀ < 0 := by
      dsimp only [w₀]
      rw [hBH.Φ_T_isometry s m₀]
      exact T_orient.timelike m₀
    have hw₀_ne : w₀ ≠ 0 := by
      intro hz; simp [hz] at hw₀_sq
    have hTw₀ : g.form (Φ_T s m₀) (T (Φ_T s m₀)) w₀ < 0 := by
      dsimp only [w₀]
      rw [← hBH.pushforward_Φ_T_eq_T s m₀, hBH.Φ_T_isometry s m₀,
        g.symmetric m₀ (T m₀) (T_orient.field m₀)]
      exact hT_or_0
    exact g.pair_neg_of_future hT_sq_s (T_orient.timelike (Φ_T s m₀))
      (by rw [g.symmetric]; exact hT_or_s) ⟨hw₀_sq.le, hTw₀.le⟩ hw₀_ne
  by_contra! hge
  have hgt : 0 < f q := lt_of_le_of_ne hge (hf_ne q).symm
  have hconn : IsPreconnected (f '' Set.univ) := isPreconnected_univ.image f hf_cont.continuousOn
  have hmem0 : (0 : ℝ) ∈ f '' Set.univ :=
    hconn.ordConnected.out ⟨m₀, Set.mem_univ m₀, rfl⟩ ⟨q, Set.mem_univ q, rfl⟩
      ⟨hf_m₀.le, hgt.le⟩
  rcases hmem0 with ⟨z, _, hfz⟩
  exact hf_ne z hfz

/-- Every stationary flow diffeomorphism `Φ_T s` preserves chronological precedence `p ≪ q`. -/
theorem SmoothStationaryVacuumBlackHole4.Φ_T_preserves_chronological
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T) (s : ℝ)
    {p q : M} (hpq : T_orient.Chronological p q) :
    T_orient.Chronological (Φ_T s p) (Φ_T s q) := by
  have hpiece : ∀ {a b : M}, T_orient.TimelikePiece a b →
      T_orient.TimelikePiece (Φ_T s a) (Φ_T s b) := by
    intro a b hab
    rcases hab with ⟨c, hc_smooth, hc_time⟩
    let c' : SmoothCurvePiece 𝓘(ℝ, Vec4) (Φ_T s a) (Φ_T s b) :=
      { start := c.start
        finish := c.finish
        ordered := c.ordered
        curve := (Φ_T s) ∘ c.curve
        start_eq := by simp [c.start_eq]
        finish_eq := by simp [c.finish_eq]
        smooth := fun t ht => ((hBH.Φ_T_smooth_at s) (c.curve t)).comp t (c.smooth t ht) }
    refine ⟨c', (hBH.Φ_T_smooth_at s).comp_contMDiffOn hc_smooth, ?_⟩
    intro t ht
    obtain ⟨hvel_sq, hvel_or⟩ := hc_time t ht
    have hchain : curveVelocity (I := 𝓘(ℝ, Vec4)) ((Φ_T s) ∘ c.curve) t =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) (c.curve t)
          (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve t) :=
      mfderiv_comp_apply t (((hBH.Φ_T_smooth_at s) (c.curve t)).mdifferentiableAt (by simp))
        ((c.smooth t ht).mdifferentiableAt (by simp)) (1 : ℝ)
    dsimp only [c']
    rw [hchain]
    have hsq' : g.form (Φ_T s (c.curve t))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) (c.curve t)
          (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve t))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) (c.curve t)
          (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve t)) < 0 := by
      rw [hBH.Φ_T_isometry s (c.curve t)]
      exact hvel_sq
    let u_or : TangentSpace 𝓘(ℝ, Vec4) (Φ_T s (c.curve t)) :=
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) (c.curve t) (T_orient.field (c.curve t))
    have hu_sq : g.form (Φ_T s (c.curve t)) u_or u_or < 0 := by
      dsimp only [u_or]
      rw [hBH.Φ_T_isometry s (c.curve t)]
      exact T_orient.timelike (c.curve t)
    have hu_or : g.form (Φ_T s (c.curve t)) u_or (T_orient.field (Φ_T s (c.curve t))) < 0 := by
      rw [g.symmetric]
      exact hBH.Φ_T_preserves_timeOrientation s (c.curve t)
    have hw_ne : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) (c.curve t)
        (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve t) ≠ 0 := by
      intro hz; simp [hz] at hsq'
    have hu_vel : g.form (Φ_T s (c.curve t)) u_or
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) (c.curve t)
          (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve t)) < 0 := by
      dsimp only [u_or]
      rw [hBH.Φ_T_isometry s (c.curve t)]
      exact hvel_or
    exact ⟨hsq', g.pair_neg_of_future hu_sq (T_orient.timelike (Φ_T s (c.curve t)))
      hu_or ⟨hsq'.le, hu_vel.le⟩ hw_ne⟩
  induction hpq with
  | single hs => exact TimeOrientation.TimelikePiece.chronological (hpiece hs)
  | tail _ hs ih => exact ih.trans (TimeOrientation.TimelikePiece.chronological (hpiece hs))

/-- Stationary invariance of `⟨⟨M_ext⟩⟩`: `Φ_T s` maps `⟨⟨M_ext⟩⟩` into `⟨⟨M_ext⟩⟩` for every `s`. -/
theorem SmoothStationaryVacuumBlackHole4.Φ_T_mapsTo_doc
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T) (s : ℝ) :
    MapsTo (Φ_T s)
      (domainOfOuterCommunications g T_orient hBH.M_ext)
      (domainOfOuterCommunications g T_orient hBH.M_ext) := by
  rintro p ⟨⟨m_minus, hm_minus, hminus⟩, ⟨m_plus, hm_plus, hplus⟩⟩
  exact ⟨⟨Φ_T s m_minus, hBH.Φ_T_mapsTo_end s hm_minus, hBH.Φ_T_preserves_chronological s hminus⟩,
    ⟨Φ_T s m_plus, hBH.Φ_T_mapsTo_end s hm_plus, hBH.Φ_T_preserves_chronological s hplus⟩⟩

/-- Connectedness of `outerEndCylinder4 R = {x ∈ ℝ⁴ | R < ‖spatialProj4 x‖}` for `0 ≤ R`. -/
theorem isConnected_outerEndCylinder4 {R : ℝ} (hR : 0 ≤ R) :
    IsConnected (outerEndCylinder4 R) := by
  let e₀ : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![R + 1, 0, 0]
  have he₀_norm : ‖e₀‖ = R + 1 := by
    have hsq : ‖e₀‖ ^ 2 = (R + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀, Fin.sum_univ_three]
    have hpos : 0 < R + 1 := by linarith
    nlinarith [norm_nonneg e₀]
  let x₀ : Vec4 := spacetimePoint4 0 e₀
  have hx₀ : x₀ ∈ outerEndCylinder4 R := by
    change R < ‖spatialProj4 x₀‖
    rw [spacetimePoint4_spatialProj4, he₀_norm]
    linarith
  have hL_sp : Continuous (spacetimePoint4 0) := by
    let L : Vec3 →ₗ[ℝ] Vec4 :=
      { toFun := spacetimePoint4 0
        map_add' := fun u v => by
          ext μ; fin_cases μ
          · simp [spacetimePoint4_zero]
          · rfl
          · rfl
          · rfl
        map_smul' := fun c u => by
          ext μ; fin_cases μ
          · simp [spacetimePoint4_zero]
          · rfl
          · rfl
          · rfl }
    exact L.continuous_of_finiteDimensional
  have hsphere_join : ∀ v : Vec3, ‖v‖ = R + 1 → 0 ≤ v 0 →
      JoinedIn {u : Vec3 | R < ‖u‖} v e₀ := by
    intro v hv_norm hv0
    let w : ℝ → Vec3 := fun θ => (1 - θ) • v + θ • e₀
    have hw_cont : Continuous w :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hw_ne : ∀ θ ∈ Icc (0 : ℝ) 1, w θ ≠ 0 := by
      intro θ hθ hzero
      rcases eq_or_lt_of_le hθ.1 with hEq | hlt
      · have hv_eq : w θ = v := by simp [w, ← hEq]
        rw [hv_eq] at hzero
        rw [hzero, norm_zero] at hv_norm
        linarith
      · have h0_pos : 0 < (w θ) 0 := by
          change 0 < (1 - θ) * v 0 + θ * (R + 1)
          have h1 : 0 ≤ (1 - θ) * v 0 := mul_nonneg (by linarith [hθ.2]) hv0
          have h2 : 0 < θ * (R + 1) := mul_pos hlt (by linarith)
          linarith
        simp [hzero] at h0_pos
    let γ_u : ℝ → Vec3 := fun θ => ((R + 1) / ‖w θ‖) • w θ
    have hγ_cont : ContinuousOn γ_u (Icc (0 : ℝ) 1) := by
      refine ContinuousOn.smul (f := fun θ : ℝ => (R + 1) / ‖w θ‖) ?_ hw_cont.continuousOn
      exact continuousOn_const.div hw_cont.norm.continuousOn fun θ hθ =>
        norm_ne_zero_iff.mpr (hw_ne θ hθ)
    refine ⟨{ toFun := fun t : unitInterval => γ_u t.1
              continuous_toFun := hγ_cont.comp_continuous continuous_subtype_val fun t => t.2
              source' := by
                change ((R + 1) / ‖w 0‖) • w 0 = v
                have hw0 : w 0 = v := by simp [w]
                rw [hw0, hv_norm, div_self (by linarith), one_smul]
              target' := by
                change ((R + 1) / ‖w 1‖) • w 1 = e₀
                have hw1 : w 1 = e₀ := by simp [w]
                rw [hw1, he₀_norm, div_self (by linarith), one_smul] }, ?_⟩
    intro t
    change R < ‖((R + 1) / ‖w t.1‖) • w t.1‖
    have hne : ‖w t.1‖ ≠ 0 := norm_ne_zero_iff.mpr (hw_ne t.1 t.2)
    have hpos : 0 < (R + 1) / ‖w t.1‖ := div_pos (by linarith) (norm_pos_iff.mpr (hw_ne t.1 t.2))
    rw [norm_smul, Real.norm_of_nonneg hpos.le, div_mul_cancel₀ _ hne]
    linarith
  have hspatial_join : ∀ u : Vec3, R < ‖u‖ → JoinedIn {w : Vec3 | R < ‖w‖} u e₀ := by
    intro u hu
    have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt hR hu
    let v : Vec3 := ((R + 1) / ‖u‖) • u
    have hv_norm : ‖v‖ = R + 1 := by
      dsimp only [v]
      have hpos : 0 < (R + 1) / ‖u‖ := div_pos (by linarith) hu_pos
      rw [norm_smul, Real.norm_of_nonneg hpos.le, div_mul_cancel₀ _ (ne_of_gt hu_pos)]
    have h_uv : JoinedIn {w : Vec3 | R < ‖w‖} u v := by
      let γ₁ : unitInterval → Vec3 := fun t => ((1 - t.1) + t.1 * ((R + 1) / ‖u‖)) • u
      have hcont₁ : Continuous γ₁ :=
        ((continuous_const.sub continuous_subtype_val).add
          (continuous_subtype_val.mul continuous_const)).smul continuous_const
      refine ⟨{ toFun := γ₁
                continuous_toFun := hcont₁
                source' := by simp [γ₁]
                target' := by simp [γ₁, v] }, ?_⟩
      intro t
      change R < ‖((1 - t.1) + t.1 * ((R + 1) / ‖u‖)) • u‖
      have hc_pos : 0 < (1 - t.1) + t.1 * ((R + 1) / ‖u‖) := by
        have h1 : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
        have h2 : 0 ≤ t.1 * ((R + 1) / ‖u‖) :=
          mul_nonneg t.2.1 (div_nonneg (by linarith) hu_pos.le)
        by_cases ht0 : t.1 = 0
        · simp [ht0]
        · have ht_pos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          have hprod_pos : 0 < t.1 * ((R + 1) / ‖u‖) :=
            mul_pos ht_pos (div_pos (by linarith) hu_pos)
          linarith
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, add_mul, mul_assoc,
        div_mul_cancel₀ (R + 1) (ne_of_gt hu_pos)]
      have h1 : (1 - t.1) * R ≤ (1 - t.1) * ‖u‖ :=
        mul_le_mul_of_nonneg_left hu.le (sub_nonneg.mpr t.2.2)
      have h2 : t.1 * R ≤ t.1 * (R + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) t.2.1
      by_cases ht1 : t.1 = 1
      · rw [ht1]; linarith
      · have hlt : (1 - t.1) * R < (1 - t.1) * ‖u‖ :=
          mul_lt_mul_of_pos_left hu (sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1))
        linarith
    by_cases hv0 : 0 ≤ v 0
    · exact h_uv.trans (hsphere_join v hv_norm hv0)
    · let s₁ : ℝ := if 0 ≤ v 1 then 1 else -1
      have hs₁_sq : s₁ ^ 2 = 1 := by
        dsimp only [s₁]; split_ifs <;> norm_num
      have hs₁_v1 : 0 ≤ s₁ * v 1 := by
        dsimp only [s₁]
        split_ifs with h1
        · simpa using h1
        · have hneg : v 1 < 0 := lt_of_not_ge h1
          linarith
      let p_mid : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, s₁ * (R + 1), 0]
      have hp_norm : ‖p_mid‖ = R + 1 := by
        have hsq : ‖p_mid‖ ^ 2 = (R + 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [p_mid, Fin.sum_univ_three, mul_pow, hs₁_sq]
        nlinarith [norm_nonneg p_mid]
      have h_vp : JoinedIn {w : Vec3 | R < ‖w‖} v p_mid := by
        let w : ℝ → Vec3 := fun θ => (1 - θ) • v + θ • p_mid
        have hw_cont : Continuous w :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hw_ne : ∀ θ ∈ Icc (0 : ℝ) 1, w θ ≠ 0 := by
          intro θ hθ hzero
          rcases eq_or_lt_of_le hθ.1 with hEq | hlt
          · have hv_eq : w θ = v := by simp [w, ← hEq]
            rw [hv_eq] at hzero
            rw [hzero, norm_zero] at hv_norm
            linarith
          · have h1_pos : 0 < s₁ * (w θ) 1 := by
              have hval : (w θ) 1 = (1 - θ) * v 1 + θ * (s₁ * (R + 1)) := rfl
              rw [hval]
              have h_expand : s₁ * ((1 - θ) * v 1 + θ * (s₁ * (R + 1))) =
                  (1 - θ) * (s₁ * v 1) + θ * s₁ ^ 2 * (R + 1) := by ring
              rw [h_expand, hs₁_sq, mul_one]
              have ha : 0 ≤ (1 - θ) * (s₁ * v 1) := mul_nonneg (by linarith [hθ.2]) hs₁_v1
              have hb : 0 < θ * (R + 1) := mul_pos hlt (by linarith)
              linarith
            simp [hzero] at h1_pos
        let γ_u : ℝ → Vec3 := fun θ => ((R + 1) / ‖w θ‖) • w θ
        have hγ_cont : ContinuousOn γ_u (Icc (0 : ℝ) 1) := by
          refine ContinuousOn.smul (f := fun θ : ℝ => (R + 1) / ‖w θ‖) ?_ hw_cont.continuousOn
          exact continuousOn_const.div hw_cont.norm.continuousOn fun θ hθ =>
            norm_ne_zero_iff.mpr (hw_ne θ hθ)
        refine ⟨{ toFun := fun t : unitInterval => γ_u t.1
                  continuous_toFun := hγ_cont.comp_continuous continuous_subtype_val fun t => t.2
                  source' := by
                    change ((R + 1) / ‖w 0‖) • w 0 = v
                    have hw0 : w 0 = v := by simp [w]
                    rw [hw0, hv_norm, div_self (by linarith), one_smul]
                  target' := by
                    change ((R + 1) / ‖w 1‖) • w 1 = p_mid
                    have hw1 : w 1 = p_mid := by simp [w]
                    rw [hw1, hp_norm, div_self (by linarith), one_smul] }, ?_⟩
        intro t
        change R < ‖((R + 1) / ‖w t.1‖) • w t.1‖
        have hne : ‖w t.1‖ ≠ 0 := norm_ne_zero_iff.mpr (hw_ne t.1 t.2)
        have hpos : 0 < (R + 1) / ‖w t.1‖ := div_pos (by linarith) (norm_pos_iff.mpr (hw_ne t.1 t.2))
        rw [norm_smul, Real.norm_of_nonneg hpos.le, div_mul_cancel₀ _ hne]
        linarith
      have hp0 : 0 ≤ p_mid 0 := by simp [p_mid]
      exact (h_uv.trans h_vp).trans (hsphere_join p_mid hp_norm hp0)
  have hpath : IsPathConnected (outerEndCylinder4 R) := by
    refine ⟨x₀, hx₀, ?_⟩
    intro x hx
    let x_t0 : Vec4 := spacetimePoint4 0 (spatialProj4 x)
    have h_t : JoinedIn (outerEndCylinder4 R) x x_t0 := by
      let γ_t : unitInterval → Vec4 := fun t =>
        spacetimePoint4 ((1 - t.1) * x 0) (spatialProj4 x)
      have h_eq : ∀ s : ℝ, spacetimePoint4 s (spatialProj4 x) =
          spacetimePoint4 0 (spatialProj4 x) + s • basisVec4 0 := by
        intro s
        have h1 := spacetimePoint4_time_shift_eq s (spacetimePoint4 0 (spatialProj4 x))
        simpa [spacetimePoint4_zero, spacetimePoint4_spatialProj4] using h1
      have hcont_t : Continuous γ_t := by
        have : γ_t = fun t : unitInterval =>
            spacetimePoint4 0 (spatialProj4 x) + ((1 - t.1) * x 0) • basisVec4 0 := by
          funext t; exact h_eq _
        rw [this]
        exact continuous_const.add
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).smul
            continuous_const)
      refine ⟨{ toFun := γ_t
                continuous_toFun := hcont_t
                source' := by
                  change spacetimePoint4 ((1 - 0) * x 0) (spatialProj4 x) = x
                  rw [sub_zero, one_mul]
                  ext μ; fin_cases μ
                  · simp [spacetimePoint4_zero]
                  · rfl
                  · rfl
                  · rfl
                target' := by
                  change spacetimePoint4 ((1 - 1) * x 0) (spatialProj4 x) = x_t0
                  simp [x_t0] }, ?_⟩
      intro t
      change R < ‖spatialProj4 (spacetimePoint4 ((1 - t.1) * x 0) (spatialProj4 x))‖
      rw [spacetimePoint4_spatialProj4]
      exact hx
    rcases hspatial_join (spatialProj4 x) hx with ⟨γ_sp, hγ_sp⟩
    have h_sp : JoinedIn (outerEndCylinder4 R) x_t0 x₀ := by
      refine ⟨γ_sp.map hL_sp, ?_⟩
      intro t
      change R < ‖spatialProj4 (spacetimePoint4 0 (γ_sp t))‖
      rw [spacetimePoint4_spatialProj4]
      exact hγ_sp t
    exact (h_t.trans h_sp).symm
  exact hpath.isConnected

/-- Connectedness of the asymptotic end `M_ext = Φ_end '' outerEndCylinder4 R_end`. -/
theorem SmoothStationaryVacuumBlackHole4.isConnected_end
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T) :
    IsConnected hBH.M_ext := by
  have himg : hBH.Φ_end '' outerEndCylinder4 hBH.R_end = hBH.M_ext := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hBH.Φ_end_maps hx
    · intro m hm
      exact ⟨hBH.Φ_end_inv m, hBH.Φ_end_inv_maps hm, hBH.Φ_end_right_inv m hm⟩
  rw [← himg]
  exact (isConnected_outerEndCylinder4 hBH.R_end_pos.le).image hBH.Φ_end
    hBH.Φ_end_smooth.continuousOn

/-- **Clopen Chronological Transitivity on `M_ext`**: for any `m₁, m₂ ∈ M_ext`, there exists a
stationary time shift `s ∈ ℝ` such that `m₁ ≪ Φ_T s m₂`. -/
theorem SmoothStationaryVacuumBlackHole4.exists_chronological_shift_on_end
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
    {m₁ m₂ : M} (hm₁ : m₁ ∈ hBH.M_ext) (hm₂ : m₂ ∈ hBH.M_ext) :
    ∃ s : ℝ, T_orient.Chronological m₁ (Φ_T s m₂) := by
  let A : Set M := {m ∈ hBH.M_ext | ∃ s : ℝ, T_orient.Chronological m₁ (Φ_T s m)}
  have hm₁A : m₁ ∈ A := by
    refine ⟨hm₁, 1, ?_⟩
    have h0 : Φ_T 0 m₁ = m₁ := hBH.Φ_T_zero m₁
    simpa [h0] using hBH.chronological_Φ_T_on_end hm₁ (show (0 : ℝ) < 1 by norm_num)
  have hA_open : IsOpen A := by
    have hA_eq : A = ⋃ s : ℝ, hBH.M_ext ∩ (Φ_T s) ⁻¹' (T_orient.chronologicalFuture {m₁}) := by
      ext m
      simp only [A, Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        TimeOrientation.chronologicalFuture, Set.mem_singleton_iff, exists_eq_left]
      exact ⟨fun ⟨hm, s, hs⟩ => ⟨s, hm, hs⟩, fun ⟨s, hm, hs⟩ => ⟨hm, s, hs⟩⟩
    rw [hA_eq]
    refine isOpen_iUnion fun s => hBH.M_ext_open.inter ?_
    exact (T_orient.isOpen_chronologicalFuture {m₁}).preimage (hBH.Φ_T_smooth_at s).continuous
  have hB_open : IsOpen (hBH.M_ext \ A) := by
    rw [isOpen_iff_mem_nhds]
    rintro m ⟨hm_end, hm_notA⟩
    have h0 : Φ_T 0 m = m := hBH.Φ_T_zero m
    have hm_lt : T_orient.Chronological m (Φ_T 1 m) := by
      simpa [h0] using hBH.chronological_Φ_T_on_end hm_end (show (0 : ℝ) < 1 by norm_num)
    have hpast_open : IsOpen (T_orient.chronologicalPast {Φ_T 1 m}) :=
      T_orient.isOpen_chronologicalPast {Φ_T 1 m}
    have hm_past : m ∈ T_orient.chronologicalPast {Φ_T 1 m} := ⟨Φ_T 1 m, rfl, hm_lt⟩
    filter_upwards [hBH.M_ext_open.mem_nhds hm_end, hpast_open.mem_nhds hm_past] with z hz_end hz_past
    refine ⟨hz_end, ?_⟩
    rintro ⟨_, s, hms⟩
    rcases hz_past with ⟨_, rfl, hzm⟩
    have hshift := hBH.Φ_T_preserves_chronological s hzm
    rw [← hBH.Φ_T_add s 1 m] at hshift
    exact hm_notA ⟨hm_end, s + 1, hms.trans hshift⟩
  have hdisj : Disjoint A (hBH.M_ext \ A) := disjoint_sdiff_self_right
  have hunion : hBH.M_ext ⊆ A ∪ (hBH.M_ext \ A) := fun m hm => by
    by_cases hmA : m ∈ A
    · exact Or.inl hmA
    · exact Or.inr ⟨hm, hmA⟩
  by_contra hno
  have hm₂_notA : m₂ ∉ A := fun hA => hno hA.2
  rcases hBH.isConnected_end.2 A (hBH.M_ext \ A) hA_open hB_open hunion
      ⟨m₁, hm₁, hm₁A⟩ ⟨m₂, hm₂, hm₂, hm₂_notA⟩ with ⟨w, _, hwA, _, hwnotA⟩
  exact hwnotA hwA

private theorem chronological_implies_transGen_causalPiece
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {p q : M} (h : T_orient.Chronological p q) :
    Relation.TransGen T_orient.CausalPiece p q := by
  induction h with
  | single hs => exact Relation.TransGen.single hs.causalPiece
  | tail _ hs ih => exact ih.tail hs.causalPiece

/-- **A. F. Radu Stationary Flow Endpoint-Freeness on `⟨⟨M_ext⟩⟩`** (`arXiv:2609.23872`, Prop. 2.1):
No stationary Killing orbit `s ↦ Φ_T s p` (`p ∈ ⟨⟨M_ext⟩⟩`) has a future (`atTop`) or past
(`atBot`) endpoint in `⟨⟨M_ext⟩⟩`. -/
theorem SmoothStationaryVacuumBlackHole4.stationary_orbit_endpointFreeOn_doc
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
    {p : M} (hp : p ∈ domainOfOuterCommunications g T_orient hBH.M_ext) :
    EndpointFreeOn (fun s => Φ_T s p) Set.univ
      (domainOfOuterCommunications g T_orient hBH.M_ext) := by
  set D : Set M := domainOfOuterCommunications g T_orient hBH.M_ext
  have hD_open : IsOpen D := isOpen_domainOfOuterCommunications g T_orient hBH.M_ext
  let x₀ : Vec4 := spacetimePoint4 0
    ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![hBH.R_end + 1, 0, 0])
  have hx₀ : x₀ ∈ outerEndCylinder4 hBH.R_end := by
    change hBH.R_end < ‖spatialProj4 x₀‖
    have hsq : ‖spatialProj4 x₀‖ ^ 2 = (hBH.R_end + 1) ^ 2 := by
      rw [spacetimePoint4_spatialProj4, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    have hpos : 0 < hBH.R_end + 1 := by linarith [hBH.R_end_pos]
    have hn : ‖spatialProj4 x₀‖ = hBH.R_end + 1 := by
      nlinarith [norm_nonneg (spatialProj4 x₀)]
    linarith
  let m₀ : M := hBH.Φ_end x₀
  have hm₀ : m₀ ∈ hBH.M_ext := hBH.Φ_end_maps hx₀
  rcases hp.1 with ⟨m_minus, hm_minus, hminus_p⟩
  rcases hp.2 with ⟨m_plus, hm_plus, hp_plus⟩
  rcases hBH.exists_chronological_shift_on_end hm₀ hm_minus with ⟨s_minus, hm₀_minus⟩
  have ht_minus : T_orient.Chronological (Φ_T (-s_minus) m₀) p := by
    have h1 := hBH.Φ_T_preserves_chronological (-s_minus) hm₀_minus
    rw [← hBH.Φ_T_add (-s_minus) s_minus m_minus, neg_add_cancel, hBH.Φ_T_zero] at h1
    exact h1.trans hminus_p
  rcases hBH.exists_chronological_shift_on_end hm_plus hm₀ with ⟨t_plus, hplus_m₀⟩
  have ht_plus : T_orient.Chronological p (Φ_T t_plus m₀) := hp_plus.trans hplus_m₀
  intro y hy
  rcases hy.1 with ⟨my_minus, hmy_minus, hmy_y⟩
  rcases hy.2 with ⟨my_plus, hmy_plus, hy_my⟩
  rcases hBH.exists_chronological_shift_on_end hm₀ hmy_minus with ⟨sy_minus, hm₀_my⟩
  have hTy_minus : T_orient.Chronological (Φ_T (-sy_minus) m₀) y := by
    have h1 := hBH.Φ_T_preserves_chronological (-sy_minus) hm₀_my
    rw [← hBH.Φ_T_add (-sy_minus) sy_minus my_minus, neg_add_cancel, hBH.Φ_T_zero] at h1
    exact h1.trans hmy_y
  rcases hBH.exists_chronological_shift_on_end hmy_plus hm₀ with ⟨Ty_plus, hmy_m₀⟩
  have hTy_plus : T_orient.Chronological y (Φ_T Ty_plus m₀) := hy_my.trans hmy_m₀
  constructor
  · intro hbot
    have hfut_open : IsOpen (T_orient.chronologicalFuture {Φ_T (-sy_minus) m₀}) :=
      T_orient.isOpen_chronologicalFuture {Φ_T (-sy_minus) m₀}
    have hy_fut : y ∈ T_orient.chronologicalFuture {Φ_T (-sy_minus) m₀} :=
      ⟨Φ_T (-sy_minus) m₀, rfl, hTy_minus⟩
    have hev : ∀ᶠ t : Set.univ in atBot,
        Φ_T t.1 p ∈ T_orient.chronologicalFuture {Φ_T (-sy_minus) m₀} :=
      hbot.eventually (hfut_open.mem_nhds hy_fut)
    have hlt_ev : ∀ᶠ t : (Set.univ : Set ℝ) in atBot, t.1 < -sy_minus - t_plus - 1 := by
      have hmap : Tendsto (fun t : (Set.univ : Set ℝ) => t.1) atBot atBot := by
        rw [Filter.tendsto_atBot]
        intro b
        rw [Filter.eventually_atBot]
        refine ⟨⟨b, trivial⟩, fun t ht => ht⟩
      exact hmap.eventually (eventually_lt_atBot (-sy_minus - t_plus - 1))
    rcases (hev.and hlt_ev).exists with ⟨⟨s, _⟩, ⟨_, rfl, h1⟩, hs_lt⟩
    have h2 : T_orient.Chronological (Φ_T s p) (Φ_T (s + t_plus) m₀) := by
      simpa [hBH.Φ_T_add] using hBH.Φ_T_preserves_chronological s ht_plus
    have h3 : T_orient.Chronological (Φ_T (s + t_plus) m₀) (Φ_T (-sy_minus) m₀) :=
      hBH.chronological_Φ_T_on_end hm₀ (by linarith)
    have hloop : T_orient.Chronological (Φ_T (-sy_minus) m₀) (Φ_T (-sy_minus) m₀) :=
      (h1.trans h2).trans h3
    have hm_doc : Φ_T (-sy_minus) m₀ ∈ D :=
      hBH.end_subset_doc (hBH.Φ_T_mapsTo_end (-sy_minus) hm₀)
    have hloop_doc : Relation.TransGen (CausalPieceIn T_orient D)
        (Φ_T (-sy_minus) m₀) (Φ_T (-sy_minus) m₀) :=
      (doc_causally_convex g T_orient hBH.M_ext hm_doc hm_doc).mpr
        (chronological_implies_transGen_causalPiece hloop)
    exact not_chronological_self_in_globallyHyperbolicDomain g T_orient hD_open
      hBH.doc_globally_hyperbolic hm_doc hloop_doc
  · intro htop
    have hpast_open : IsOpen (T_orient.chronologicalPast {Φ_T Ty_plus m₀}) :=
      T_orient.isOpen_chronologicalPast {Φ_T Ty_plus m₀}
    have hy_past : y ∈ T_orient.chronologicalPast {Φ_T Ty_plus m₀} :=
      ⟨Φ_T Ty_plus m₀, rfl, hTy_plus⟩
    have hev : ∀ᶠ t : Set.univ in atTop,
        Φ_T t.1 p ∈ T_orient.chronologicalPast {Φ_T Ty_plus m₀} :=
      htop.eventually (hpast_open.mem_nhds hy_past)
    have hgt_ev : ∀ᶠ t : (Set.univ : Set ℝ) in atTop, Ty_plus + s_minus + 1 < t.1 := by
      have hmap : Tendsto (fun t : (Set.univ : Set ℝ) => t.1) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro b
        rw [Filter.eventually_atTop]
        refine ⟨⟨b, trivial⟩, fun t ht => ht⟩
      exact hmap.eventually (eventually_gt_atTop (Ty_plus + s_minus + 1))
    rcases (hev.and hgt_ev).exists with ⟨⟨s, _⟩, ⟨_, rfl, h1⟩, hs_gt⟩
    have h2 : T_orient.Chronological (Φ_T (s - s_minus) m₀) (Φ_T s p) := by
      have hshift := hBH.Φ_T_preserves_chronological s ht_minus
      simpa [sub_eq_add_neg, hBH.Φ_T_add] using hshift
    have h3 : T_orient.Chronological (Φ_T Ty_plus m₀) (Φ_T (s - s_minus) m₀) :=
      hBH.chronological_Φ_T_on_end hm₀ (by linarith)
    have hloop : T_orient.Chronological (Φ_T Ty_plus m₀) (Φ_T Ty_plus m₀) :=
      (h3.trans h2).trans h1
    have hm_doc : Φ_T Ty_plus m₀ ∈ D :=
      hBH.end_subset_doc (hBH.Φ_T_mapsTo_end Ty_plus hm₀)
    have hloop_doc : Relation.TransGen (CausalPieceIn T_orient D)
        (Φ_T Ty_plus m₀) (Φ_T Ty_plus m₀) :=
      (doc_causally_convex g T_orient hBH.M_ext hm_doc hm_doc).mpr
        (chronological_implies_transGen_causalPiece hloop)
    exact not_chronological_self_in_globallyHyperbolicDomain g T_orient hD_open
      hBH.doc_globally_hyperbolic hm_doc hloop_doc

/-- **Global Non-Vanishing of the Stationary Killing Field on `⟨⟨M_ext⟩⟩`**:
For every `SmoothStationaryVacuumBlackHole4`, `T p ≠ 0` at every point `p ∈ ⟨⟨M_ext⟩⟩`
(any stationary fixed point inside `⟨⟨M_ext⟩⟩` would violate
`stationary_orbit_endpointFreeOn_doc`). -/
theorem SmoothStationaryVacuumBlackHole4.killing_ne_zero_on_doc
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
    {p : M} (hp : p ∈ domainOfOuterCommunications g T_orient hBH.M_ext) :
    T p ≠ 0 := by
  intro hTp0
  have hconst : ∀ s : ℝ, Φ_T s p = p := by
    intro s
    let c := chartAt Vec4 p
    let A : Set ℝ := {t : ℝ | Φ_T t p = p}
    have h0A : (0 : ℝ) ∈ A := hBH.Φ_T_zero p
    have hA_closed : IsClosed A :=
      isClosed_eq (hBH.Φ_T_orbit_smooth p).continuous continuous_const
    have hA_open : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      intro t₀ ht₀
      have hp_src : p ∈ c.source := mem_chart_source Vec4 p
      have horb_cont : Continuous (fun t => Φ_T t p) := (hBH.Φ_T_orbit_smooth p).continuous
      have hpre_open : IsOpen ((fun t => Φ_T t p) ⁻¹' c.source) :=
        c.open_source.preimage horb_cont
      have ht₀_pre : t₀ ∈ (fun t => Φ_T t p) ⁻¹' c.source := by
        change Φ_T t₀ p ∈ c.source
        rw [ht₀]; exact hp_src
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open t₀ ht₀_pre
      refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ_pos) ?_
      intro t ht
      let f : ℝ → Vec4 := fun u => c (Φ_T u p)
      have hf_deriv : ∀ u ∈ Metric.ball t₀ δ, HasDerivAt f 0 u := by
        intro u hu
        have hu_src : Φ_T u p ∈ c.source := hball hu
        have hc_smooth : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ c (Φ_T u p) :=
          contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hu_src
        have hd := chart_curve_hasDerivAt hc_smooth ((hBH.Φ_T_orbit_smooth p) u)
        have hvel0 : curveVelocity (I := 𝓘(ℝ, Vec4)) (fun r => Φ_T r p) u = 0 := by
          rw [hBH.Φ_T_velocity_at p u, ← hBH.pushforward_Φ_T_eq_T u p, hTp0, map_zero]
        rw [hvel0, map_zero] at hd
        exact hd
      have hconv : Convex ℝ (Metric.ball t₀ δ) := convex_ball t₀ δ
      have hf_eq : f t = f t₀ := by
        apply Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) hconv
        · intro u hu
          exact (hf_deriv u hu).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hu)
            (hf_deriv u hu).differentiableAt]
          ext
          rw [(hf_deriv u hu).hasFDerivAt.fderiv]
          simp
        · exact ht
        · exact Metric.mem_ball_self hδ_pos
      have ht_src : Φ_T t p ∈ c.source := hball ht
      have h_inj := c.injOn ht_src ht₀_pre hf_eq
      exact h_inj.trans ht₀
    have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨0, h0A⟩
    have hsA : s ∈ A := by rw [hA_univ]; trivial
    exact hsA
  have hfree := (hBH.stationary_orbit_endpointFreeOn_doc hp p hp).2
  apply hfree
  have hfun : (fun t : (Set.univ : Set ℝ) => Φ_T t.1 p) = fun _ => p := by
    funext t; exact hconst t.1
  rw [hfun]
  exact tendsto_const_nhds

/-! ## 3. Intrinsic `NT`, Ergoregion Confinement & Deduction of Ergosurface Condition `(E)` -/

/-- Stationary flow cylinder `Φ_T(ℝ × K) = {Φ_T s k | s ∈ ℝ, k ∈ K}` over a subset `K ⊆ M`. -/
def stationaryCylinder {M : Type} (Φ_T : ℝ → M → M) (K : Set M) : Set M :=
  {q : M | ∃ s : ℝ, ∃ k ∈ K, Φ_T s k = q}

/-- Closed ergoregion `{p ∈ D | 0 ≤ g(T p, T p)}` inside a domain `D ⊆ M`. -/
def closedErgoregion
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (D : Set M) : Set M :=
  {p ∈ D | 0 ≤ g.form p (T p) (T p)}

/-- Inextendible affinely parametrized future-directed `T`-orthogonal null geodesic `γ : J → D`
(zero Killing energy `E = -g(T, γ') = 0`). -/
def IsInextendibleOrthogonalNullGeodesic
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (D : Set M) (J : Set ℝ) (γ : ℝ → M) : Prop :=
  ∃ D_cov : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _),
    g.toPseudoRiemannianMetric.Compatible D_cov ∧
    D_cov.torsion = 0 ∧
    J.Nonempty ∧ IsOpen J ∧ OrdConnected J ∧
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ J ∧
    GeodesicExponential.IsGeodesicOn D_cov γ J ∧
    MapsTo γ J D ∧
    EndpointFreeOn γ J D ∧
    ∀ t ∈ J,
      curveVelocity (I := 𝓘(ℝ, Vec4)) γ t ≠ 0 ∧
      g.form (γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t)
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) = 0 ∧
      g.form (γ t) (T_orient.field (γ t))
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) < 0 ∧
      g.form (γ t) (T (γ t))
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) = 0

/-- **Intrinsic Orthogonal Non-Trapping (`NT`)** on `D` modulo the stationary flow `Φ_T`
(Ionescu–Klainerman *Surv. Differ. Geom.* **20** (2015), 123–156; A. F. Radu, `arXiv:2609.23872`,
§1.1, Assumption `NT`): no inextendible future-directed `T`-orthogonal null geodesic in `D` has its
entire orbit trapped inside `stationaryCylinder Φ_T K` for a compact subset `K ⊆ D`. -/
def SatisfiesOrthogonalNontrapping
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) (D : Set M) : Prop :=
  ∀ (J : Set ℝ) (γ : ℝ → M),
    IsInextendibleOrthogonalNullGeodesic g T_orient T D J γ →
      ∀ K : Set M, IsCompact K → K ⊆ D →
        ¬ MapsTo γ J (stationaryCylinder Φ_T K)

/-- Stronger one-sided (future/past half-ray) **Orthogonal Non-Trapping** on `D` modulo `Φ_T`:
no inextendible `T`-orthogonal null geodesic in `D` remains inside `stationaryCylinder Φ_T K`
(`K ⊆ D` compact) on any future half-ray `{t ∈ J | t₀ ≤ t}` or past half-ray `{t ∈ J | t ≤ t₀}`. -/
def SatisfiesHalfRayOrthogonalNontrapping
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) (D : Set M) : Prop :=
  ∀ (J : Set ℝ) (γ : ℝ → M),
    IsInextendibleOrthogonalNullGeodesic g T_orient T D J γ →
      ∀ K : Set M, IsCompact K → K ⊆ D →
        ∀ t₀ ∈ J,
          ¬ MapsTo γ {t ∈ J | t₀ ≤ t} (stationaryCylinder Φ_T K) ∧
          ¬ MapsTo γ {t ∈ J | t ≤ t₀} (stationaryCylinder Φ_T K)

theorem satisfiesOrthogonalNontrapping_of_halfRay
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M}
    {Φ_T : ℝ → M → M} {D : Set M}
    (h : SatisfiesHalfRayOrthogonalNontrapping g T_orient T Φ_T D) :
    SatisfiesOrthogonalNontrapping g T_orient T Φ_T D := by
  intro J γ hγ K hKc hKD hmaps
  have hhr := h J γ hγ K hKc hKD
  obtain ⟨_, _, _, ⟨t₀, ht₀⟩, _⟩ := hγ
  exact (hhr t₀ ht₀).1 (hmaps.mono_left fun _ ht => ht.1)

/-- **Pointwise Ergoregion Confinement of `T`-Orthogonal Null Vectors**:
Every nonzero null vector `v ∈ T_p M` orthogonal to `T p` forces `0 ≤ g(T p, T p)`. -/
theorem ergoregion_nonneg_of_orthogonal_null_vector
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    {p : M} {v : TangentSpace 𝓘(ℝ, Vec4) p}
    (hv_ne : v ≠ 0) (hv_null : g.form p v v = 0) (hv_orth : g.form p (T p) v = 0) :
    0 ≤ g.form p (T p) (T p) := by
  by_contra! htimelike
  have hpos : 0 < g.form p v v :=
    ObserverFrame.positive_perpendicular g htimelike hv_ne hv_orth
  linarith

/-- **Global Ergoregion Confinement of `T`-Orthogonal Null Geodesics**:
Every `T`-orthogonal null geodesic in `D` is confined at all affine parameters to
`closedErgoregion g T D = {p ∈ D | 0 ≤ g(T p, T p)}`. -/
theorem mapsTo_closedErgoregion_of_orthogonal_null_geodesic
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    {D : Set M} {J : Set ℝ} {γ : ℝ → M}
    (hγ : IsInextendibleOrthogonalNullGeodesic g T_orient T D J γ) :
    MapsTo γ J (closedErgoregion g T D) := by
  obtain ⟨_, _, _, _, _, _, _, _, hmapsD, _, horth⟩ := hγ
  intro t ht
  obtain ⟨hne, hnull, _, hT⟩ := horth t ht
  exact ⟨hmapsD ht, ergoregion_nonneg_of_orthogonal_null_vector g T hne hnull hT⟩

/-- **Unconditional `NT` Elimination on Ergoregion-Free Exteriors**:
If `T` is everywhere timelike on `D` (`∀ p ∈ D, g(T p, T p) < 0`), there exist no `T`-orthogonal
null geodesics in `D`, so both half-ray `NT` and full-orbit `NT` hold unconditionally. -/
theorem satisfiesHalfRayOrthogonalNontrapping_of_timelike_killing
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) {D : Set M}
    (htimelike : ∀ p ∈ D, g.form p (T p) (T p) < 0) :
    SatisfiesHalfRayOrthogonalNontrapping g T_orient T Φ_T D := by
  intro J γ hγ
  have hergo := mapsTo_closedErgoregion_of_orthogonal_null_geodesic g T_orient T hγ
  obtain ⟨_, _, _, ⟨t₀, ht₀⟩, _⟩ := hγ
  obtain ⟨hD₀, hnonneg⟩ := hergo ht₀
  exact False.elim ((not_le_of_gt (htimelike (γ t₀) hD₀)) hnonneg)

theorem satisfiesOrthogonalNontrapping_of_timelike_killing
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M) {D : Set M}
    (htimelike : ∀ p ∈ D, g.form p (T p) (T p) < 0) :
    SatisfiesOrthogonalNontrapping g T_orient T Φ_T D :=
  satisfiesOrthogonalNontrapping_of_halfRay
    (satisfiesHalfRayOrthogonalNontrapping_of_timelike_killing g T_orient T Φ_T htimelike)

/-- On `outerEndCylinder4 hBH.R_end`, `dΦ_end(e_0)` coincides identically with `T ∘ Φ_end`. -/
theorem SmoothStationaryVacuumBlackHole4.pushforward_end_basisVec0_eq_T
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
    {x : Vec4} (hx : x ∈ outerEndCylinder4 hBH.R_end) :
    mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) hBH.Φ_end x (basisVec4 0) = T (hBH.Φ_end x) := by
  let σ : ℝ → Vec4 := fun s => x + s • basisVec4 0
  have hσ0 : σ 0 = x := by simp [σ]
  have hσ_diff : HasFDerivAt σ ((ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec4 0)) 0 := by
    simpa [σ] using (hasFDerivAt_id (0 : ℝ)).smul_const (basisVec4 0) |>.const_add x
  have hσ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) σ 0 :=
    hσ_diff.differentiableAt.mdifferentiableAt
  have hΦ_mdiff : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) hBH.Φ_end (σ 0) := by
    rw [hσ0]
    exact (hBH.Φ_end_smooth.contMDiffAt
      ((isOpen_outerEndCylinder4 hBH.R_end).mem_nhds hx)).mdifferentiableAt (by simp)
  have hfun : hBH.Φ_end ∘ σ = fun s => Φ_T s (hBH.Φ_end x) := by
    funext s
    change hBH.Φ_end (x + s • basisVec4 0) = Φ_T s (hBH.Φ_end x)
    rw [← spacetimePoint4_time_shift_eq s x]
    exact hBH.Φ_end_equivariant_T s x hx
  have hvel : curveVelocity (I := 𝓘(ℝ, Vec4)) (hBH.Φ_end ∘ σ) 0 = T (hBH.Φ_end x) := by
    rw [hfun]
    exact hBH.Φ_T_velocity (hBH.Φ_end x)
  have hchain : curveVelocity (I := 𝓘(ℝ, Vec4)) (hBH.Φ_end ∘ σ) 0 =
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) hBH.Φ_end (σ 0)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) σ 0 (1 : ℝ)) :=
    mfderiv_comp_apply 0 hΦ_mdiff hσ_mdiff (1 : ℝ)
  have hσ_vel : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) σ 0 (1 : ℝ) : Vec4) = basisVec4 0 := by
    rw [mfderiv_eq_fderiv, hσ_diff.fderiv]
    exact one_smul ℝ (basisVec4 0)
  rw [← hvel, hchain, hσ0]
  exact congrArg (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) hBH.Φ_end x) hσ_vel.symm

/-- Asymptotic flatness forces `T` to be strictly timelike (`g(T, T) < 0`) throughout the outer
asymptotic region `{Φ_end x | max R_end C_af < ‖spatialProj4 x‖}` (and `T_timelike_on_end` ensures
this on all of `M_ext`). -/
theorem SmoothStationaryVacuumBlackHole4.killing_timelike_on_outer_end
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
    {x : Vec4} (hx : x ∈ outerEndCylinder4 (max hBH.R_end hBH.C_af)) :
    g.form (hBH.Φ_end x) (T (hBH.Φ_end x)) (T (hBH.Φ_end x)) < 0 := by
  have hr_gt_end : hBH.R_end < ‖spatialProj4 x‖ := lt_of_le_of_lt (le_max_left _ _) hx
  exact (hBH.T_timelike_on_end (hBH.Φ_end x) (hBH.Φ_end_maps hr_gt_end)).1

/-- No `T`-orthogonal null geodesic can ever enter `M_ext` (or in particular the outer asymptotic
region `hBH.Φ_end '' outerEndCylinder4 (max hBH.R_end hBH.C_af)`). -/
theorem SmoothStationaryVacuumBlackHole4.orthogonal_null_disjoint_end
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
    {D : Set M} {J : Set ℝ} {γ : ℝ → M}
    (hγ : IsInextendibleOrthogonalNullGeodesic g T_orient T D J γ) :
    Disjoint (γ '' J) hBH.M_ext := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, htJ, rfl⟩ hm
  have hergo := mapsTo_closedErgoregion_of_orthogonal_null_geodesic g T_orient T hγ htJ
  exact (not_le_of_gt (hBH.T_timelike_on_end (γ t) hm).1) hergo.2

/-- **Lorentzian Null-Orthogonality Positive-Semidefiniteness & Collinearity**:
In any Lorentzian tangent space `(T_p M, g_p)`, if `k ≠ 0` is null (`g_p(k, k) = 0`) and `w` is
orthogonal to `k` (`g_p(k, w) = 0`), then `0 ≤ g_p(w, w)`, with `g_p(w, w) ≤ 0` if and only if
`w` is a scalar multiple of `k`. -/
theorem null_orthogonal_nonneg_and_collinear
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_orient : TimeOrientation g)
    {p : M} {k w : TangentSpace 𝓘(ℝ, Vec4) p}
    (hk_ne : k ≠ 0) (hk_null : g.form p k k = 0) (hkw : g.form p k w = 0) :
    0 ≤ g.form p w w ∧ (g.form p w w ≤ 0 → ∃ c : ℝ, w = c • k) := by
  let t : TangentSpace 𝓘(ℝ, Vec4) p := T_orient.field p
  have ht_sq : g.form p t t < 0 := T_orient.timelike p
  have htk_ne : g.form p t k ≠ 0 := by
    intro h0
    have hpos := ObserverFrame.positive_perpendicular g ht_sq hk_ne h0
    linarith
  let c : ℝ := g.form p t w / g.form p t k
  let y : TangentSpace 𝓘(ℝ, Vec4) p := w - c • k
  have hty : g.form p t y = 0 := by
    dsimp only [y, c]
    simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ htk_ne, sub_self]
  have hyy : g.form p y y = g.form p w w := by
    dsimp only [y]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hk_null, hkw,
      g.symmetric p w k]
    ring
  by_cases hy0 : y = 0
  · have hw_eq : w = c • k := sub_eq_zero.mp hy0
    have hww0 : g.form p w w = 0 := by rw [← hyy, hy0]; simp
    exact ⟨by linarith, fun _ => ⟨c, hw_eq⟩⟩
  · have hy_pos : 0 < g.form p y y := ObserverFrame.positive_perpendicular g ht_sq hy0 hty
    rw [hyy] at hy_pos
    exact ⟨hy_pos.le, fun hle => False.elim ((not_lt_of_ge hle) hy_pos)⟩

/-- **Unconditional Deduction of Alexakis's Ergosurface Condition `(E)` from `NT`**:
For every `SmoothStationaryVacuumBlackHole4` and every compatible torsion-free connection `D_cov` on
`(M, g)`, if `SatisfiesOrthogonalNontrapping` holds on `⟨⟨M_ext⟩⟩`, then at **every** ergosurface
point `p ∈ ⟨⟨M_ext⟩⟩` (`g(T p, T p) = 0`), the stationary acceleration `D_cov T p (T p)`
(`= -(1/2) ∇(g(T, T))(p)`) is **strictly spacelike**:
`0 < g_p(D_cov T p (T p), D_cov T p (T p))`
(establishing Alexakis's ergosurface non-degeneracy Condition `(E)`, `arXiv:2612.32747v1`, without
assuming a rotational Killing field). -/
theorem SmoothStationaryVacuumBlackHole4.ergosurface_condition_E_of_orthogonalNontrapping
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T_orient : TimeOrientation g}
    {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M} {Φ_T : ℝ → M → M}
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
    (hNT : SatisfiesOrthogonalNontrapping g T_orient T Φ_T
      (domainOfOuterCommunications g T_orient hBH.M_ext))
    (D_cov : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D_cov)
    (htorsion : D_cov.torsion = 0)
    {p : M} (hp : p ∈ domainOfOuterCommunications g T_orient hBH.M_ext)
    (hergo0 : g.form p (T p) (T p) = 0) :
    0 < g.form p (D_cov T p (T p)) (D_cov T p (T p)) := by
  set D : Set M := domainOfOuterCommunications g T_orient hBH.M_ext
  have hTp_ne : T p ≠ 0 := hBH.killing_ne_zero_on_doc hp
  have hT_mdiff : ∀ q : M,
      MDifferentiableAt 𝓘(ℝ, Vec4) (𝓘(ℝ, Vec4).prod 𝓘(ℝ, Vec4))
        (fun x => Bundle.TotalSpace.mk' Vec4 x (T x)) q :=
    fun q => (hBH.T_smooth q).mdifferentiableAt (by simp)
  have hdef : ∀ q : M, g.toPseudoRiemannianMetric.deformation D_cov T q = 0 :=
    (g.toPseudoRiemannianMetric.isIntrinsicKillingOn_iff_deformation D_cov hcompat htorsion T
      Set.univ (fun q _ => hT_mdiff q)).mp hBH.T_killing |> fun h q => h q trivial
  have hskew : ∀ (q : M) (u v : TangentSpace 𝓘(ℝ, Vec4) q),
      g.form q (D_cov T q u) v + g.form q (D_cov T q v) u = 0 := by
    intro q u v
    exact DFunLike.congr_fun (DFunLike.congr_fun (hdef q) u) v
  have horth_p : g.form p (T p) (D_cov T p (T p)) = 0 := by
    have h2 := hskew p (T p) (T p)
    have hsym := g.symmetric p (T p) (D_cov T p (T p))
    linarith
  obtain ⟨hnonneg, hcollinear⟩ :=
    null_orthogonal_nonneg_and_collinear g T_orient hTp_ne hergo0 horth_p
  by_contra! hle
  rcases hcollinear hle with ⟨κ₀, hκ₀⟩
  -- Propagate `D_cov T (Φ_T s p) (T (Φ_T s p)) = κ₀ • T (Φ_T s p)` along the stationary orbit:
  have hpair_inv : ∀ s : ℝ,
      (g.toPseudoRiemannianMetric.pairField T T) ∘ (Φ_T s) =
        g.toPseudoRiemannianMetric.pairField T T := by
    intro s
    funext q
    change g.form (Φ_T s q) (T (Φ_T s q)) (T (Φ_T s q)) = g.form q (T q) (T q)
    rw [← hBH.pushforward_Φ_T_eq_T s q, hBH.Φ_T_isometry s q (T q) (T q)]
  have hacc_formula : ∀ (q : M) (u : TangentSpace 𝓘(ℝ, Vec4) q),
      mvfderiv 𝓘(ℝ, Vec4) (g.toPseudoRiemannianMetric.pairField T T) q u =
        -2 * g.form q (D_cov T q (T q)) u := by
    intro q u
    have h1 := hcompat q T T (hT_mdiff q) (hT_mdiff q) u
    have h2 := hskew q u (T q)
    have hmv : mvfderiv 𝓘(ℝ, Vec4) (g.toPseudoRiemannianMetric.pairField T T) q u =
        g.form q (D_cov T q u) (T q) + g.form q (D_cov T q u) (T q) := h1
    rw [hmv]
    linarith
  have hacc_orbit : ∀ s : ℝ, D_cov T (Φ_T s p) (T (Φ_T s p)) = κ₀ • T (Φ_T s p) := by
    intro s
    apply g.toPseudoRiemannianMetric.eq_of_form_eq
    intro w
    let u : TangentSpace 𝓘(ℝ, Vec4) p :=
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T (-s)) (Φ_T s p) w
    have hw_eq : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p u = w := by
      dsimp only [u]
      have hcomp_id : (Φ_T s) ∘ (Φ_T (-s)) = id := by
        funext z
        change Φ_T s (Φ_T (-s) z) = z
        rw [← hBH.Φ_T_add s (-s) z, add_neg_cancel, hBH.Φ_T_zero]
      have h1 : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T (-s)) (Φ_T s p) :=
        ((hBH.Φ_T_smooth_at (-s)) (Φ_T s p)).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) (Φ_T (-s) (Φ_T s p)) :=
        ((hBH.Φ_T_smooth_at s) _).mdifferentiableAt (by simp)
      have hp_back : Φ_T (-s) (Φ_T s p) = p := by
        rw [← hBH.Φ_T_add (-s) s p, neg_add_cancel, hBH.Φ_T_zero]
      have hchain := mfderiv_comp (Φ_T s p) h2 h1
      rw [hcomp_id, mfderiv_id] at hchain
      have happly := DFunLike.congr_fun hchain.symm w
      revert happly h2
      rw [hp_back]
      intro _ happly
      exact happly
    rw [← hw_eq]
    have hN_mdiff : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ)
        (g.toPseudoRiemannianMetric.pairField T T) (Φ_T s p) :=
      g.toPseudoRiemannianMetric.pairField_mdifferentiableAt T T (Φ_T s p)
        (hT_mdiff (Φ_T s p)) (hT_mdiff (Φ_T s p))
    have hΦ_mdiff : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p :=
      ((hBH.Φ_T_smooth_at s) p).mdifferentiableAt (by simp)
    have hchain_N :
        mvfderiv 𝓘(ℝ, Vec4) (g.toPseudoRiemannianMetric.pairField T T) (Φ_T s p)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p u) =
        mvfderiv 𝓘(ℝ, Vec4) (g.toPseudoRiemannianMetric.pairField T T) p u := by
      have hc := DFunLike.congr_fun (mvfderiv_comp p hN_mdiff hΦ_mdiff) u
      rw [hpair_inv s] at hc
      exact hc.symm
    have lhs_eq := hacc_formula (Φ_T s p) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p u)
    have rhs_eq := hacc_formula p u
    rw [lhs_eq, rhs_eq] at hchain_N
    have hg_eq : g.form (Φ_T s p) (D_cov T (Φ_T s p) (T (Φ_T s p)))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p u) =
        g.form p (D_cov T p (T p)) u := by
      linarith
    rw [hg_eq, hκ₀, ← hBH.pushforward_Φ_T_eq_T s p, ← map_smul,
      hBH.Φ_T_isometry s p (κ₀ • T p) u]
  -- Choose `ε ∈ {+1, -1}` so that `ε • T (Φ_T s p)` is everywhere future-null along the orbit:
  have hTor_ne : g.form p (T_orient.field p) (T p) ≠ 0 := by
    intro h0
    have hpos := ObserverFrame.positive_perpendicular g (T_orient.timelike p) hTp_ne h0
    linarith
  let ε : ℝ := if g.form p (T_orient.field p) (T p) < 0 then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  have hε_ne : ε ≠ 0 := by dsimp only [ε]; split_ifs <;> norm_num
  have hε_fut_p : g.form p (T_orient.field p) (ε • T p) < 0 := by
    dsimp only [ε]
    split_ifs with hlt
    · simpa using hlt
    · have hgt : 0 < g.form p (T_orient.field p) (T p) :=
        lt_of_le_of_ne (not_lt.mp hlt) hTor_ne.symm
      simp only [neg_one_smul, map_neg]
      linarith
  have hε_fut_orbit : ∀ s : ℝ,
      g.form (Φ_T s p) (T_orient.field (Φ_T s p)) (ε • T (Φ_T s p)) < 0 := by
    intro s
    let u_or : TangentSpace 𝓘(ℝ, Vec4) (Φ_T s p) :=
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (Φ_T s) p (T_orient.field p)
    have hu_sq : g.form (Φ_T s p) u_or u_or < 0 := by
      dsimp only [u_or]
      rw [hBH.Φ_T_isometry s p]
      exact T_orient.timelike p
    have hu_or : g.form (Φ_T s p) u_or (T_orient.field (Φ_T s p)) < 0 := by
      rw [g.symmetric]
      exact hBH.Φ_T_preserves_timeOrientation s p
    have hv_null : g.form (Φ_T s p) (ε • T (Φ_T s p)) (ε • T (Φ_T s p)) = 0 := by
      rw [← hBH.pushforward_Φ_T_eq_T s p, ← map_smul, hBH.Φ_T_isometry s p]
      simp [hergo0]
    have hv_u : g.form (Φ_T s p) u_or (ε • T (Φ_T s p)) < 0 := by
      dsimp only [u_or]
      rw [← hBH.pushforward_Φ_T_eq_T s p, ← map_smul, hBH.Φ_T_isometry s p]
      exact hε_fut_p
    have hv_ne : (ε • T (Φ_T s p) : TangentSpace 𝓘(ℝ, Vec4) (Φ_T s p)) ≠ 0 := by
      intro hz
      have := congrArg (ε⁻¹ • ·) hz
      rw [inv_smul_smul₀ hε_ne, smul_zero] at this
      exact hBH.killing_ne_zero_on_doc (hBH.Φ_T_mapsTo_doc s hp) this
    exact g.pair_neg_of_future hu_sq (T_orient.timelike (Φ_T s p)) hu_or
      ⟨hv_null.le, hv_u.le⟩ hv_ne
  -- Construct the affine reparametrization `(J, r)` solving `r'' + (ε * κ₀) * (r')² = 0`
  -- together with its explicit order-preserving inverse `r_inv : ℝ → J`:
  have hexists_reparam :
      ∃ (J : Set ℝ) (r r' r'' : ℝ → ℝ) (r_inv : ℝ → J),
        J.Nonempty ∧ IsOpen J ∧ OrdConnected J ∧
        ContDiffOn ℝ ∞ r J ∧
        (∀ t ∈ J, 0 < r' t ∧ HasDerivAt r (r' t) t ∧ HasDerivAt r' (r'' t) t ∧
          r'' t + (ε * κ₀) * (r' t) ^ 2 = 0) ∧
        (∀ u : ℝ, r (r_inv u).1 = u) ∧
        Tendsto r_inv atBot atBot ∧
        Tendsto r_inv atTop atTop := by
    set a : ℝ := ε * κ₀
    rcases lt_trichotomy a 0 with ha_neg | ha_zero | ha_pos
    · let r_inv : ℝ → Set.Iio (0 : ℝ) := fun u =>
        ⟨Real.exp (a * u) / a, div_neg_of_pos_of_neg (Real.exp_pos _) ha_neg⟩
      refine ⟨Set.Iio 0, fun t => Real.log (a * t) / a, fun t => 1 / (a * t),
        fun t => -a / (a * t) ^ 2, r_inv, ⟨-1, show (-1 : ℝ) < 0 by norm_num⟩, isOpen_Iio,
        ordConnected_Iio, ?_, ?_, ?_, ?_, ?_⟩
      · refine ContDiffOn.div_const ?_ a
        intro t ht
        have hat_pos : 0 < a * t := mul_pos_of_neg_of_neg ha_neg ht
        exact ((Real.contDiffAt_log.mpr (ne_of_gt hat_pos)).comp t
          (contDiff_const.mul contDiff_id).contDiffAt).contDiffWithinAt
      · intro t ht
        have hat_pos : 0 < a * t := mul_pos_of_neg_of_neg ha_neg ht
        have hat_ne : a * t ≠ 0 := ne_of_gt hat_pos
        have ha_ne : a ≠ 0 := ne_of_lt ha_neg
        have hd1 : HasDerivAt (fun u => Real.log (a * u) / a) (1 / (a * t)) t := by
          have hmul : HasDerivAt (fun u => a * u) a t := by
            simpa using (hasDerivAt_id t).const_mul a
          have hlog : HasDerivAt (fun u => Real.log (a * u)) (a / (a * t)) t :=
            hmul.log hat_ne
          convert hlog.div_const a using 1
          field_simp [ha_ne, hat_ne]
        have hd2 : HasDerivAt (fun u => 1 / (a * u)) (-a / (a * t) ^ 2) t := by
          have hmul : HasDerivAt (fun u => a * u) a t := by
            simpa using (hasDerivAt_id t).const_mul a
          convert (hasDerivAt_const t (1 : ℝ)).div hmul hat_ne using 1
          ring
        refine ⟨by positivity, hd1, hd2, ?_⟩
        field_simp [hat_ne]
        ring
      · intro u
        have ha_ne : a ≠ 0 := ne_of_lt ha_neg
        dsimp only [r_inv]
        rw [mul_div_cancel₀ _ ha_ne, Real.log_exp, mul_div_cancel_left₀ u ha_ne]
      · rw [Filter.tendsto_atBot]
        intro ⟨t₀, ht₀⟩
        rw [Filter.eventually_atBot]
        have hat₀_pos : 0 < a * t₀ := mul_pos_of_neg_of_neg ha_neg ht₀
        refine ⟨Real.log (a * t₀) / a, fun u hu => ?_⟩
        change Real.exp (a * u) / a ≤ t₀
        have hau_ge : a * (Real.log (a * t₀) / a) ≤ a * u :=
          mul_le_mul_of_nonpos_left hu ha_neg.le
        rw [mul_div_cancel₀ _ (ne_of_lt ha_neg)] at hau_ge
        have hexp_ge : a * t₀ ≤ Real.exp (a * u) := by
          rw [← Real.exp_log hat₀_pos]
          exact Real.exp_le_exp.mpr hau_ge
        have hdiv := div_le_div_of_nonpos_of_le ha_neg.le hexp_ge
        simpa [mul_div_cancel_left₀ t₀ (ne_of_lt ha_neg)] using hdiv
      · rw [Filter.tendsto_atTop]
        intro ⟨t₀, ht₀⟩
        rw [Filter.eventually_atTop]
        have hat₀_pos : 0 < a * t₀ := mul_pos_of_neg_of_neg ha_neg ht₀
        refine ⟨Real.log (a * t₀) / a, fun u hu => ?_⟩
        change t₀ ≤ Real.exp (a * u) / a
        have hau_le : a * u ≤ a * (Real.log (a * t₀) / a) :=
          mul_le_mul_of_nonpos_left hu ha_neg.le
        rw [mul_div_cancel₀ _ (ne_of_lt ha_neg)] at hau_le
        have hexp_le : Real.exp (a * u) ≤ a * t₀ := by
          rw [← Real.exp_log hat₀_pos]
          exact Real.exp_le_exp.mpr hau_le
        have hdiv := div_le_div_of_nonpos_of_le ha_neg.le hexp_le
        simpa [mul_div_cancel_left₀ t₀ (ne_of_lt ha_neg)] using hdiv
    · refine ⟨Set.univ, fun t => t, fun _ => 1, fun _ => 0, fun u => ⟨u, trivial⟩,
        ⟨0, trivial⟩, isOpen_univ, ordConnected_univ, contDiff_id.contDiffOn, ?_,
        fun _ => rfl, ?_, ?_⟩
      · intro t _
        refine ⟨by norm_num, hasDerivAt_id t, hasDerivAt_const t (1 : ℝ), ?_⟩
        simp [ha_zero]
      · rw [Filter.tendsto_atBot]
        intro ⟨t₀, _⟩
        rw [Filter.eventually_atBot]
        exact ⟨t₀, fun u hu => hu⟩
      · rw [Filter.tendsto_atTop]
        intro ⟨t₀, _⟩
        rw [Filter.eventually_atTop]
        exact ⟨t₀, fun u hu => hu⟩
    · let r_inv : ℝ → Set.Ioi (0 : ℝ) := fun u =>
        ⟨Real.exp (a * u) / a, div_pos (Real.exp_pos _) ha_pos⟩
      refine ⟨Set.Ioi 0, fun t => Real.log (a * t) / a, fun t => 1 / (a * t),
        fun t => -a / (a * t) ^ 2, r_inv, ⟨1, show (0 : ℝ) < 1 by norm_num⟩, isOpen_Ioi,
        ordConnected_Ioi, ?_, ?_, ?_, ?_, ?_⟩
      · refine ContDiffOn.div_const ?_ a
        intro t ht
        have hat_pos : 0 < a * t := mul_pos ha_pos ht
        exact ((Real.contDiffAt_log.mpr (ne_of_gt hat_pos)).comp t
          (contDiff_const.mul contDiff_id).contDiffAt).contDiffWithinAt
      · intro t ht
        have hat_pos : 0 < a * t := mul_pos ha_pos ht
        have hat_ne : a * t ≠ 0 := ne_of_gt hat_pos
        have ha_ne : a ≠ 0 := ne_of_gt ha_pos
        have hd1 : HasDerivAt (fun u => Real.log (a * u) / a) (1 / (a * t)) t := by
          have hmul : HasDerivAt (fun u => a * u) a t := by
            simpa using (hasDerivAt_id t).const_mul a
          have hlog : HasDerivAt (fun u => Real.log (a * u)) (a / (a * t)) t :=
            hmul.log hat_ne
          convert hlog.div_const a using 1
          field_simp [ha_ne, hat_ne]
        have hd2 : HasDerivAt (fun u => 1 / (a * u)) (-a / (a * t) ^ 2) t := by
          have hmul : HasDerivAt (fun u => a * u) a t := by
            simpa using (hasDerivAt_id t).const_mul a
          convert (hasDerivAt_const t (1 : ℝ)).div hmul hat_ne using 1
          ring
        refine ⟨by positivity, hd1, hd2, ?_⟩
        field_simp [hat_ne]
        ring
      · intro u
        have ha_ne : a ≠ 0 := ne_of_gt ha_pos
        dsimp only [r_inv]
        rw [mul_div_cancel₀ _ ha_ne, Real.log_exp, mul_div_cancel_left₀ u ha_ne]
      · rw [Filter.tendsto_atBot]
        intro ⟨t₀, ht₀⟩
        rw [Filter.eventually_atBot]
        have hat₀_pos : 0 < a * t₀ := mul_pos ha_pos ht₀
        refine ⟨Real.log (a * t₀) / a, fun u hu => ?_⟩
        change Real.exp (a * u) / a ≤ t₀
        have hau_le : a * u ≤ a * (Real.log (a * t₀) / a) :=
          mul_le_mul_of_nonneg_left hu ha_pos.le
        rw [mul_div_cancel₀ _ (ne_of_gt ha_pos)] at hau_le
        have hexp_le : Real.exp (a * u) ≤ a * t₀ := by
          rw [← Real.exp_log hat₀_pos]
          exact Real.exp_le_exp.mpr hau_le
        have hdiv := div_le_div_of_nonneg_right hexp_le ha_pos.le
        simpa [mul_div_cancel_left₀ t₀ (ne_of_gt ha_pos)] using hdiv
      · rw [Filter.tendsto_atTop]
        intro ⟨t₀, ht₀⟩
        rw [Filter.eventually_atTop]
        have hat₀_pos : 0 < a * t₀ := mul_pos ha_pos ht₀
        refine ⟨Real.log (a * t₀) / a, fun u hu => ?_⟩
        change t₀ ≤ Real.exp (a * u) / a
        have hau_ge : a * (Real.log (a * t₀) / a) ≤ a * u :=
          mul_le_mul_of_nonneg_left hu ha_pos.le
        rw [mul_div_cancel₀ _ (ne_of_gt ha_pos)] at hau_ge
        have hexp_ge : a * t₀ ≤ Real.exp (a * u) := by
          rw [← Real.exp_log hat₀_pos]
          exact Real.exp_le_exp.mpr hau_ge
        have hdiv := div_le_div_of_nonneg_right hexp_ge ha_pos.le
        simpa [mul_div_cancel_left₀ t₀ (ne_of_gt ha_pos)] using hdiv
  rcases hexists_reparam with
    ⟨J, r, r', r'', r_inv, hJ_ne, hJ_open, hJ_ord, hr_smooth, hr_ode, hrinv_eq, hrinv_bot,
      hrinv_top⟩
  let s_fn : ℝ → ℝ := fun t => ε * r t
  let γ : ℝ → M := fun t => Φ_T (s_fn t) p
  have hs_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ s_fn J :=
    ((contDiffOn_const (c := ε)).mul hr_smooth).contMDiffOn
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ J :=
    (hBH.Φ_T_orbit_smooth p).comp_contMDiffOn hs_smooth
  have hγ_vel : ∀ t ∈ J, curveVelocity (I := 𝓘(ℝ, Vec4)) γ t = (ε * r' t) • T (γ t) := by
    intro t ht
    let q : M := γ t
    let c := chartAt Vec4 q
    have hc_mem : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M := IsManifold.chart_mem_maximalAtlas q
    have hq_src : q ∈ c.source := mem_chart_source Vec4 q
    have hd_lhs : HasDerivAt (c ∘ γ)
        (mvfderiv 𝓘(ℝ, Vec4) c q (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t)) t :=
      chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc_mem hq_src)
        (hγ_smooth.contMDiffAt (hJ_open.mem_nhds ht))
    have hd_orb : HasDerivAt (c ∘ (fun u => Φ_T u p))
        (mvfderiv 𝓘(ℝ, Vec4) c q (T q)) (s_fn t) := by
      have hd := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc_mem hq_src)
        ((hBH.Φ_T_orbit_smooth p) (s_fn t))
      rwa [hBH.Φ_T_velocity_at p (s_fn t)] at hd
    have hs_hd : HasDerivAt s_fn (ε * r' t) t := (hr_ode t ht).2.1.const_mul ε
    have hd_rhs : HasDerivAt (c ∘ γ)
        (mvfderiv 𝓘(ℝ, Vec4) c q ((ε * r' t) • T q)) t := by
      rw [map_smul]
      exact hd_orb.scomp t hs_hd
    have hmv_eq : mvfderiv 𝓘(ℝ, Vec4) c q (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) =
        mvfderiv 𝓘(ℝ, Vec4) c q ((ε * r' t) • T q) :=
      hd_lhs.unique hd_rhs
    obtain ⟨e, he⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc_mem hq_src
    apply e.injective
    change (e : TangentSpace 𝓘(ℝ, Vec4) q →L[ℝ] Vec4) _ =
      (e : TangentSpace 𝓘(ℝ, Vec4) q →L[ℝ] Vec4) _
    rw [he]
    exact hmv_eq
  have hγ_geo : GeodesicExponential.IsGeodesicOn D_cov γ J := by
    refine ⟨hγ_smooth, ?_⟩
    intro c hc t ht hγt_src
    let b4 : Module.Basis (Fin 4) ℝ Vec4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let Vc : M → Vec4 := AtlasConnection.coordinateVelocity c T
    have hVc_smooth : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ Vc (γ t) :=
      AtlasConnection.coordinateVelocity_smooth c hc hγt_src T (hBH.T_smooth (γ t))
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ t :=
      hγ_smooth.contMDiffAt (hJ_open.mem_nhds ht)
    have hVc_hd : HasDerivAt (Vc ∘ γ)
        (mvfderiv 𝓘(ℝ, Vec4) Vc (γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t)) t :=
      chart_curve_hasDerivAt hVc_smooth hγ_at
    have hs'_hd : HasDerivAt (fun u => ε * r' u) (ε * r'' t) t :=
      (hr_ode t ht).2.2.1.const_mul ε
    have hprod_hd : HasDerivAt (fun u => (ε * r' u) • Vc (γ u))
        ((ε * r'' t) • Vc (γ t) +
          (ε * r' t) • mvfderiv 𝓘(ℝ, Vec4) Vc (γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t)) t := by
      rw [add_comm]
      exact hs'_hd.smul hVc_hd
    have hev_cv : (fun u => (ε * r' u) • Vc (γ u)) =ᶠ[𝓝 t]
        GeodesicExponential.chartVelocity c γ := by
      filter_upwards [hJ_open.mem_nhds ht] with u hu
      unfold GeodesicExponential.chartVelocity
      rw [hγ_vel u hu, map_smul]
      rfl
    have hcv_hd := hprod_hd.congr_of_eventuallyEq hev_cv.symm
    have hproj := AtlasChart.projected_covariant_action_vec b4 c hc D_cov hγt_src T
      (hT_mdiff (γ t)) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t)
    have hD_along : D_cov T (γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) =
        (ε * r' t * κ₀) • T (γ t) := by
      rw [hγ_vel t ht, map_smul, hacc_orbit (s_fn t), smul_smul]
    have hsym_eq := AtlasChart.connectionSymbol_apply b4 c hc D_cov hγt_src
      (GeodesicExponential.chartVelocity c γ t) (GeodesicExponential.chartVelocity c γ t)
    have hcv_t : GeodesicExponential.chartVelocity c γ t = (ε * r' t) • Vc (γ t) := by
      unfold GeodesicExponential.chartVelocity
      rw [hγ_vel t ht, map_smul]
      rfl
    have hrhs_eq :
        ((ε * r'' t) • Vc (γ t) +
          (ε * r' t) • mvfderiv 𝓘(ℝ, Vec4) Vc (γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t)) =
        -mvfderiv 𝓘(ℝ, Vec4) c (γ t)
          (D_cov (AtlasChart.field c (GeodesicExponential.chartVelocity c γ t)) (γ t)
            (AtlasChart.field c (GeodesicExponential.chartVelocity c γ t) (γ t))) := by
      rw [← hsym_eq]
      have hproj' : mvfderiv 𝓘(ℝ, Vec4) Vc (γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) =
          (ε * r' t * κ₀) • Vc (γ t) -
            AtlasChart.connectionSymbol b4 c D_cov (γ t) (Vc (γ t))
              (GeodesicExponential.chartVelocity c γ t) := by
        have hp1 := hproj
        rw [hD_along, map_smul] at hp1
        change (ε * r' t * κ₀) • Vc (γ t) =
          mvfderiv 𝓘(ℝ, Vec4) Vc (γ t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ t) +
            AtlasChart.connectionSymbol b4 c D_cov (γ t) (Vc (γ t))
              (GeodesicExponential.chartVelocity c γ t) at hp1
        exact eq_sub_of_add_eq hp1.symm
      rw [hproj', smul_sub, ← add_sub_assoc]
      have hcoef0 : (ε * r'' t) • Vc (γ t) + (ε * r' t) • ((ε * r' t * κ₀) • Vc (γ t)) = 0 := by
        rw [smul_smul, ← add_smul]
        have hode0 := (hr_ode t ht).2.2.2
        have hscalar : ε * r'' t + ε * r' t * (ε * r' t * κ₀) =
            ε * (r'' t + (ε * κ₀) * (r' t) ^ 2) := by
          have : ε * r' t * (ε * r' t * κ₀) = ε * ((ε * κ₀) * (r' t) ^ 2) := by
            calc ε * r' t * (ε * r' t * κ₀) = ε * (ε * κ₀ * (r' t) ^ 2) := by ring
              _ = ε * ((ε * κ₀) * (r' t) ^ 2) := by ring
          -- wait: ε * r' t * (ε * r' t * κ₀) = ε² * κ₀ * (r' t)² = κ₀ * (r' t)², while ε * (ε * κ₀) = ε² * κ₀!
          rw [show ε * r' t * (ε * r' t * κ₀) = ε ^ 2 * κ₀ * (r' t) ^ 2 by ring,
            show ε * (r'' t + (ε * κ₀) * (r' t) ^ 2) = ε * r'' t + ε ^ 2 * κ₀ * (r' t) ^ 2 by ring]
        rw [hscalar, hode0, mul_zero, zero_smul]
      rw [hcoef0, zero_sub]
      congr 1
      nth_rw 2 [hcv_t]
      rw [hcv_t]
      simp only [map_smul, smul_apply]
    rwa [hrhs_eq] at hcv_hd
  have hγ_mapsD : MapsTo γ J D := fun t _ => hBH.Φ_T_mapsTo_doc (s_fn t) hp
  have hγ_free : EndpointFreeOn γ J D := by
    intro y hy
    have hfree_orb := hBH.stationary_orbit_endpointFreeOn_doc hp y hy
    let g_inv : ↥(Set.univ : Set ℝ) → J := fun z => r_inv (ε * z.1)
    have horb_eq : (fun z : (Set.univ : Set ℝ) => Φ_T z.1 p) = (fun t : J => γ t.1) ∘ g_inv := by
      funext z
      change Φ_T z.1 p = Φ_T (ε * r (r_inv (ε * z.1)).1) p
      rw [hrinv_eq (ε * z.1)]
      have hz_eq : ε * (ε * z.1) = z.1 := by
        calc ε * (ε * z.1) = ε ^ 2 * z.1 := by ring
          _ = 1 * z.1 := by rw [hε_sq]
          _ = z.1 := one_mul z.1
      rw [hz_eq]
    have hval_bot : Tendsto (fun z : (Set.univ : Set ℝ) => z.1) atBot atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      rw [Filter.eventually_atBot]
      exact ⟨⟨b, trivial⟩, fun z hz => hz⟩
    have hval_top : Tendsto (fun z : (Set.univ : Set ℝ) => z.1) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      rw [Filter.eventually_atTop]
      exact ⟨⟨b, trivial⟩, fun z hz => hz⟩
    have hε_cases : ε = 1 ∨ ε = -1 := by
      dsimp only [ε]; split_ifs <;> simp
    rcases hε_cases with hε1 | hε_neg1
    · have hg_bot : Tendsto g_inv atBot atBot := by
        have h1 : g_inv = r_inv ∘ fun z : (Set.univ : Set ℝ) => z.1 := by
          funext z; simp [g_inv, hε1]
        rw [h1]
        exact hrinv_bot.comp hval_bot
      have hg_top : Tendsto g_inv atTop atTop := by
        have h1 : g_inv = r_inv ∘ fun z : (Set.univ : Set ℝ) => z.1 := by
          funext z; simp [g_inv, hε1]
        rw [h1]
        exact hrinv_top.comp hval_top
      refine ⟨fun hb => hfree_orb.1 ?_, fun ht => hfree_orb.2 ?_⟩
      · rw [horb_eq]; exact hb.comp hg_bot
      · rw [horb_eq]; exact ht.comp hg_top
    · have hneg_bot_top : Tendsto (fun z : (Set.univ : Set ℝ) => -z.1) atBot atTop :=
        Filter.tendsto_neg_atBot_atTop.comp hval_bot
      have hneg_top_bot : Tendsto (fun z : (Set.univ : Set ℝ) => -z.1) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp hval_top
      have hg_bot_top : Tendsto g_inv atBot atTop := by
        have h1 : g_inv = r_inv ∘ fun z : (Set.univ : Set ℝ) => -z.1 := by
          funext z; simp [g_inv, hε_neg1]
        rw [h1]
        exact hrinv_top.comp hneg_bot_top
      have hg_top_bot : Tendsto g_inv atTop atBot := by
        have h1 : g_inv = r_inv ∘ fun z : (Set.univ : Set ℝ) => -z.1 := by
          funext z; simp [g_inv, hε_neg1]
        rw [h1]
        exact hrinv_bot.comp hneg_top_bot
      refine ⟨fun hb => hfree_orb.2 ?_, fun ht => hfree_orb.1 ?_⟩
      · rw [horb_eq]; exact hb.comp hg_top_bot
      · rw [horb_eq]; exact ht.comp hg_bot_top
  have hγ_orth_null : IsInextendibleOrthogonalNullGeodesic g T_orient T D J γ := by
    refine ⟨D_cov, hcompat, htorsion, hJ_ne, hJ_open, hJ_ord, hγ_smooth, hγ_geo, hγ_mapsD,
      hγ_free, ?_⟩
    intro t ht
    have hr'_pos : 0 < r' t := (hr_ode t ht).1
    have hvel := hγ_vel t ht
    have hvel_alt : curveVelocity (I := 𝓘(ℝ, Vec4)) γ t = r' t • (ε • T (γ t)) := by
      rw [hvel, smul_smul, mul_comm]
    have hT_null_t : g.form (γ t) (T (γ t)) (T (γ t)) = 0 := by
      have hinv := congrFun (hpair_inv (s_fn t)) p
      change g.form (γ t) (T (γ t)) (T (γ t)) = g.form p (T p) (T p) at hinv
      exact hinv.trans hergo0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hzero
      rw [hvel_alt] at hzero
      have h1 := congrArg ((r' t)⁻¹ • ·) hzero
      rw [inv_smul_smul₀ (ne_of_gt hr'_pos), smul_zero] at h1
      have h2 := congrArg (ε⁻¹ • ·) h1
      rw [inv_smul_smul₀ hε_ne, smul_zero] at h2
      exact hBH.killing_ne_zero_on_doc (hγ_mapsD ht) h2
    · rw [hvel]
      simp [hT_null_t]
    · rw [hvel_alt, map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hr'_pos (hε_fut_orbit (s_fn t))
    · rw [hvel]
      simp [hT_null_t]
  have hmaps_cyl : MapsTo γ J (stationaryCylinder Φ_T {p}) := fun t _ => ⟨s_fn t, p, rfl, rfl⟩
  exact hNT J γ hγ_orth_null {p} isCompact_singleton (Set.singleton_subset_iff.mpr hp) hmaps_cyl

/-! ## 4. Flagship Reduction Propositions (`NT`-Conditional Uniqueness & `NT` Elimination) -/

/-- **`NT`-Conditional Smooth Stationary Vacuum Black Hole Uniqueness**:
Every `SmoothStationaryVacuumBlackHole4` whose domain of outer communications `⟨⟨M_ext⟩⟩` satisfies
`SatisfiesOrthogonalNontrapping` is globally `Φ_T`-equivariantly isometric to a single Kerr
exterior `kerrExteriorDomain4 M_mass a_spin` (`0 < M_mass`, `|a_spin| ≤ M_mass`). -/
def NTConditionalBlackHoleUniqueness : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M)
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T),
    SatisfiesOrthogonalNontrapping g T_orient T Φ_T
      (domainOfOuterCommunications g T_orient hBH.M_ext) →
    ∃ (M_mass a_spin : ℝ),
      Nonempty (IsStationaryKerrExteriorIsometry4 g T_orient Φ_T
        (domainOfOuterCommunications g T_orient hBH.M_ext) M_mass a_spin)

/-- **Global Orthogonal Non-Trapping (`NT`) on Smooth Stationary Pure-Vacuum Black Hole Exteriors**:
Every `SmoothStationaryVacuumBlackHole4` satisfies `SatisfiesOrthogonalNontrapping` on `⟨⟨M_ext⟩⟩`. -/
def StationaryVacuumOrthogonalNontrapping : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (T_orient : TimeOrientation g)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
    (Φ_T : ℝ → M → M)
    (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T),
    SatisfiesOrthogonalNontrapping g T_orient T Φ_T
      (domainOfOuterCommunications g T_orient hBH.M_ext)

/-- Decomposition of the unconditional flagship conjecture into `NTConditionalBlackHoleUniqueness`
plus `StationaryVacuumOrthogonalNontrapping`. -/
theorem claim_of_nt_conditional_uniqueness_and_nt_elimination
    (hUniqNT : NTConditionalBlackHoleUniqueness)
    (hNT : StationaryVacuumOrthogonalNontrapping) :
    Claim.smooth_stationary_vacuum_black_hole_uniqueness :=
  fun M _ _ _ _ _ g T_orient T Φ_T hBH =>
    hUniqNT M g T_orient T Φ_T hBH (hNT M g T_orient T Φ_T hBH)

set_option linter.style.haveILetI false in
/-- If `NTConditionalBlackHoleUniqueness` holds while the unconditional conjecture
`Claim.smooth_stationary_vacuum_black_hole_uniqueness` fails, then there exists a smooth stationary
pure-vacuum black hole admitting an inextendible `T`-orthogonal null geodesic trapped in a
`Φ_T`-cylinder over a compact subset `K ⊆ closedErgoregion g T ⟨⟨M_ext⟩⟩` strictly disjoint from
`M_ext`. -/
theorem exists_ergoregion_trapped_orthogonal_null_geodesic_of_not_claim
    (hUniqNT : NTConditionalBlackHoleUniqueness)
    (hNot : ¬ Claim.smooth_stationary_vacuum_black_hole_uniqueness) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace Vec4 M) (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
      (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
      (T_orient : TimeOrientation g)
      (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Vec4) M)
      (Φ_T : ℝ → M → M)
      (hBH : SmoothStationaryVacuumBlackHole4 M g T_orient T Φ_T)
      (J : Set ℝ) (γ : ℝ → M) (K : Set M),
      IsInextendibleOrthogonalNullGeodesic g T_orient T
        (domainOfOuterCommunications g T_orient hBH.M_ext) J γ ∧
      IsCompact K ∧
      K ⊆ closedErgoregion g T (domainOfOuterCommunications g T_orient hBH.M_ext) ∧
      Disjoint K hBH.M_ext ∧
      MapsTo γ J (stationaryCylinder Φ_T K) := by
  have hNotNT : ¬ StationaryVacuumOrthogonalNontrapping :=
    fun hNT => hNot (claim_of_nt_conditional_uniqueness_and_nt_elimination hUniqNT hNT)
  unfold StationaryVacuumOrthogonalNontrapping at hNotNT
  push Not at hNotNT
  rcases hNotNT with ⟨M, inst1, inst2, inst3, inst4, inst5, g, T_orient, T, Φ_T, hBH, hFail⟩
  letI := inst1; have := inst2; have := inst3; letI := inst4; have := inst5
  unfold SatisfiesOrthogonalNontrapping at hFail
  push Not at hFail
  rcases hFail with ⟨J, γ, hγ, K₀, hK₀_compact, hK₀_sub, hmaps₀⟩
  set D : Set M := domainOfOuterCommunications g T_orient hBH.M_ext
  let K : Set M := K₀ ∩ closedErgoregion g T D
  have hErgo_closed_in_K₀ : IsClosed (closedErgoregion g T D ∩ K₀) := by
    have hcont_N : Continuous (g.toPseudoRiemannianMetric.pairField T T) :=
      g.toPseudoRiemannianMetric.continuous_pair continuous_id hBH.T_smooth.continuous
        hBH.T_smooth.continuous
    have hclosed_all : IsClosed {q : M | 0 ≤ g.form q (T q) (T q)} :=
      isClosed_le continuous_const hcont_N
    have h_eq : closedErgoregion g T D ∩ K₀ = {q : M | 0 ≤ g.form q (T q) (T q)} ∩ K₀ := by
      ext q
      simp only [closedErgoregion, Set.mem_inter_iff, Set.mem_ofPred]
      exact ⟨fun ⟨⟨_, hq⟩, hK⟩ => ⟨hq, hK⟩, fun ⟨hq, hK⟩ => ⟨⟨hK₀_sub hK, hq⟩, hK⟩⟩
    rw [h_eq]
    exact hclosed_all.inter hK₀_compact.isClosed
  have hK_eq : K = closedErgoregion g T D ∩ K₀ := Set.inter_comm _ _
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    exact hK₀_compact.of_isClosed_subset hErgo_closed_in_K₀ Set.inter_subset_right
  have hK_sub : K ⊆ closedErgoregion g T D := Set.inter_subset_right
  have hK_disj : Disjoint K hBH.M_ext := by
    rw [Set.disjoint_left]
    intro q hq hm
    exact (not_le_of_gt (hBH.T_timelike_on_end q hm).1) (hK_sub hq).2
  have hmaps : MapsTo γ J (stationaryCylinder Φ_T K) := by
    intro t ht
    rcases hmaps₀ ht with ⟨s, k, hk₀, hsk⟩
    have hγ_ergo := (mapsTo_closedErgoregion_of_orthogonal_null_geodesic g T_orient T hγ ht).2
    have hk_ergo : 0 ≤ g.form k (T k) (T k) := by
      have hinv : g.form (Φ_T s k) (T (Φ_T s k)) (T (Φ_T s k)) = g.form k (T k) (T k) := by
        rw [← hBH.pushforward_Φ_T_eq_T s k, hBH.Φ_T_isometry s k (T k) (T k)]
      rw [← hinv, hsk]
      exact hγ_ergo
    exact ⟨s, k, ⟨hk₀, hK₀_sub hk₀, hk_ergo⟩, hsk⟩
  exact ⟨M, inst1, inst2, inst3, inst4, inst5, g, T_orient, T, Φ_T, hBH, J, γ, K,
    hγ, hK_compact, hK_sub, hK_disj, hmaps⟩

end TruthMines.Results.BlackHoleUniqueness
