module

public import TruthMines.Core.Geometry.Lorentzian.CauchySplitting.CauchySections
public import TruthMines.Core.Geometry.Lorentzian.CauchyIsometry
public import TruthMines.Core.Geometry.Lorentzian.LocalIsometry
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Maximal
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.CausalEscape
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.CausalCharacter
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.TimeSeparation
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AvezSeifert
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Causal convexity, acausality, and compactness for globally hyperbolic Cauchy surfaces

This module collects the causal-structure tools needed for the
Choquet-Bruhat--Geroch maximal globally hyperbolic development (MGHD)
theorem:

* The disjoint open decomposition `M = I⁻(Σ) ⊔ Σ ⊔ I⁺(Σ)` and closure
  `J±(Σ) = Σ ∪ I±(Σ)` for an achronal Cauchy hypersurface `Σ`.
* Strict acausality of any smooth spacelike achronal hypersurface.
* Diamond convexity: if `U ⊆ M` is open and `Σ` is Cauchy in `U`, then
  `J⁻(p) ∩ J⁺(Σ) ⊆ U` for `p ∈ U ∩ J⁺(Σ)`, its past dual, and hence
  `causalDiamond p q ⊆ U` for all `p, q ∈ U`.
* Causal, chronological, diamond, and time-separation invariance under
  time-orientation-preserving isometric open embeddings fixing a Cauchy
  hypersurface.
* Compactness of `J⁻(p) ∩ Σ`, `J⁺(p) ∩ Σ`, `J⁻(p) ∩ J⁺(Σ)`, and
  `J⁺(p) ∩ J⁻(Σ)` in a globally hyperbolic spacetime with a spacelike
  achronal Cauchy hypersurface.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle Topology
open scoped ContDiff Manifold

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

noncomputable section

private theorem csInf_mem_closure' {s : Set ℝ} (hne : s.Nonempty) (hbb : BddBelow s) :
    sInf s ∈ closure s := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf s < sInf s + ε)
  exact ⟨x, hx, by rw [Real.dist_eq, abs_of_nonpos (by linarith [csInf_le hbb hx])]; linarith⟩

private theorem csSup_mem_closure' {s : Set ℝ} (hne : s.Nonempty) (hba : BddAbove s) :
    sSup s ∈ closure s := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup hne (by linarith : sSup s - ε < sSup s)
  exact ⟨x, hx, by rw [Real.dist_eq, abs_of_nonneg (by linarith [le_csSup hba hx])]; linarith⟩

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "I₀" => 𝓘(ℝ, E)


variable {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}

/-! ### Partition of a spacetime by an achronal Cauchy hypersurface -/

/-- Every event in a strongly causal, `σ`-compact spacetime with a Cauchy
hypersurface `A` lies on `A`, in `I⁺(A)`, or in `I⁻(A)`. -/
theorem mem_or_chronological_of_cauchy [T2Space M] [SigmaCompactSpace M]
    (strong : T.StronglyCausal) {A : Set M} (hC : T.IsCauchyOn A univ) (x : M) :
    x ∈ A ∨ x ∈ T.chronologicalFuture A ∨ x ∈ T.chronologicalPast A := by
  obtain ⟨F⟩ := CauchySplitting.exists_timelike_maximal_flow (T := T)
  obtain ⟨t, ⟨ht, hhit⟩, _⟩ := F.cauchy_hit_existsUnique strong hC x
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · right; left
    refine ⟨F.native.flow t x, hhit, ?_⟩
    simpa [F.native.initial] using F.orbit_chronological ht (F.orbitDomain_zero x) hneg
  · left
    simpa [F.native.initial] using hhit
  · right; right
    refine ⟨F.native.flow t x, hhit, ?_⟩
    simpa [F.native.initial] using F.orbit_chronological (F.orbitDomain_zero x) ht hpos

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- An achronal subset is disjoint from its chronological future. -/
theorem disjoint_self_chronologicalFuture {A : Set M} (hA : CauchySplitting.Achronal T A) :
    Disjoint A (T.chronologicalFuture A) :=
  disjoint_left.2 fun x hx ⟨a, ha, hax⟩ => hA a ha x hx hax

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- An achronal subset is disjoint from its chronological past. -/
theorem disjoint_self_chronologicalPast {A : Set M} (hA : CauchySplitting.Achronal T A) :
    Disjoint A (T.chronologicalPast A) :=
  disjoint_left.2 fun x hx ⟨a, ha, hxa⟩ => hA x hx a ha hxa

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- An achronal subset has disjoint chronological future and chronological past. -/
theorem disjoint_chronologicalFuture_past {A : Set M} (hA : CauchySplitting.Achronal T A) :
    Disjoint (T.chronologicalFuture A) (T.chronologicalPast A) :=
  disjoint_left.2 fun _ ⟨a, ha, hax⟩ ⟨b, hb, hxb⟩ => hA a ha b hb (hax.trans hxb)

/-- For an achronal Cauchy hypersurface `A`, `J⁺(A) = A ∪ I⁺(A)`. -/
theorem causalFuture_eq_union_chronologicalFuture [T2Space M] [SigmaCompactSpace M]
    (strong : T.StronglyCausal) {A : Set M}
    (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ) :
    T.causalFuture A = A ∪ T.chronologicalFuture A := by
  ext x
  constructor
  · rintro ⟨a, ha, hax⟩
    rcases mem_or_chronological_of_cauchy strong hC x with hxA | hxF | ⟨b, hb, hxb⟩
    · exact Or.inl hxA
    · exact Or.inr hxF
    · exact (hA a ha b hb (hax.trans_chronological hxb)).elim
  · rintro (hxA | ⟨a, ha, hax⟩)
    · exact ⟨x, hxA, Relation.ReflTransGen.refl⟩
    · exact ⟨a, ha, hax.causal⟩

/-- For an achronal Cauchy hypersurface `A`, `J⁻(A) = A ∪ I⁻(A)`. -/
theorem causalPast_eq_union_chronologicalPast [T2Space M] [SigmaCompactSpace M]
    (strong : T.StronglyCausal) {A : Set M}
    (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ) :
    T.causalPast A = A ∪ T.chronologicalPast A := by
  ext x
  constructor
  · rintro ⟨b, hb, hxb⟩
    rcases mem_or_chronological_of_cauchy strong hC x with hxA | ⟨a, ha, hax⟩ | hxP
    · exact Or.inl hxA
    · exact (hA a ha b hb (hax.trans_causal hxb)).elim
    · exact Or.inr hxP
  · rintro (hxA | ⟨b, hb, hxb⟩)
    · exact ⟨x, hxA, Relation.ReflTransGen.refl⟩
    · exact ⟨b, hb, hxb.causal⟩

/-- `J⁺(A)` is closed for an achronal Cauchy hypersurface `A`. -/
theorem isClosed_causalFuture_of_cauchy [T2Space M] [SigmaCompactSpace M]
    (strong : T.StronglyCausal) {A : Set M}
    (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ) :
    IsClosed (T.causalFuture A) := by
  have heq : T.causalFuture A = (T.chronologicalPast A)ᶜ := by
    ext x
    rw [causalFuture_eq_union_chronologicalFuture strong hA hC]
    constructor
    · rintro (hxA | hxF) hxP
      · exact disjoint_left.1 (disjoint_self_chronologicalPast hA) hxA hxP
      · exact disjoint_left.1 (disjoint_chronologicalFuture_past hA) hxF hxP
    · intro hnot
      rcases mem_or_chronological_of_cauchy strong hC x with hxA | hxF | hxP
      · exact Or.inl hxA
      · exact Or.inr hxF
      · exact (hnot hxP).elim
  rw [heq]
  exact (T.isOpen_chronologicalPast A).isClosed_compl

/-- `J⁻(A)` is closed for an achronal Cauchy hypersurface `A`. -/
theorem isClosed_causalPast_of_cauchy [T2Space M] [SigmaCompactSpace M]
    (strong : T.StronglyCausal) {A : Set M}
    (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ) :
    IsClosed (T.causalPast A) := by
  have heq : T.causalPast A = (T.chronologicalFuture A)ᶜ := by
    ext x
    rw [causalPast_eq_union_chronologicalPast strong hA hC]
    constructor
    · rintro (hxA | hxP) hxF
      · exact disjoint_left.1 (disjoint_self_chronologicalFuture hA) hxA hxF
      · exact disjoint_left.1 (disjoint_chronologicalFuture_past hA) hxF hxP
    · intro hnot
      rcases mem_or_chronological_of_cauchy strong hC x with hxA | hxF | hxP
      · exact Or.inl hxA
      · exact (hnot hxF).elim
      · exact Or.inr hxP
  rw [heq]
  exact (T.isOpen_chronologicalFuture A).isClosed_compl

/-- `J⁺(A) ∩ J⁻(A) = A` for an achronal Cauchy hypersurface `A`. -/
theorem causalFuture_inter_causalPast_eq [T2Space M] [SigmaCompactSpace M]
    (strong : T.StronglyCausal) {A : Set M}
    (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ) :
    T.causalFuture A ∩ T.causalPast A = A := by
  rw [causalFuture_eq_union_chronologicalFuture strong hA hC,
      causalPast_eq_union_chronologicalPast strong hA hC]
  ext x
  constructor
  · rintro ⟨hxA | hxF, hxA' | hxP⟩
    · exact hxA
    · exact hxA
    · exact hxA'
    · exact (disjoint_left.1 (disjoint_chronologicalFuture_past hA) hxF hxP).elim
  · intro hxA
    exact ⟨Or.inl hxA, Or.inl hxA⟩

/-- An achronal Cauchy hypersurface is closed. -/
theorem isClosed_of_achronal_cauchy [T2Space M] [SigmaCompactSpace M]
    (strong : T.StronglyCausal) {A : Set M}
    (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ) :
    IsClosed A := by
  rw [← causalFuture_inter_causalPast_eq strong hA hC]
  exact (isClosed_causalFuture_of_cauchy strong hA hC).inter
    (isClosed_causalPast_of_cauchy strong hA hC)

/-! ### Acausality of smooth spacelike achronal Cauchy hypersurfaces -/

/-- A smooth spacelike achronal Cauchy hypersurface in a globally hyperbolic
spacetime is strictly acausal: no two distinct points are causally related. -/
theorem acausal_of_spacelike_achronal_cauchy {X S : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X] [TopologicalSpace S]
    [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S]
    [T2Space M] [SigmaCompactSpace M]
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ E)
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    (m : SpacelikeMarking G X S)
    (hA : CauchySplitting.Achronal T (range m.map))
    (hC : T.IsCauchyOn (range m.map) univ)
    {p q : M} (hp : p ∈ range m.map) (hq : q ∈ range m.map) (hpq : T.Causal p q) :
    p = q := by
  by_contra hne
  obtain ⟨D, met, tor, c, hc, gc, hmax⟩ :=
    GeodesicExponential.avez_seifert strong hpq hne (compact p q)
  have hlen_zero : c.properTime G = 0 := by
    by_contra hnz
    have hpos : 0 < c.properTime G := lt_of_le_of_ne (c.properTime_nonneg) (Ne.symm hnz)
    have htim : c.IsFutureTimelike T := c.timelike_of_affine_positive_length met gc hc hpos
    exact hA p hp q hq (Relation.TransGen.single ⟨c, htim⟩)
  have hspeed_zero : c.properTimeSpeed G c.start = 0 := by
    have h := c.affine_length met gc
    rw [hlen_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (sub_ne_zero.2 c.ordered.ne')
  have hnull : G.form p (curveVelocity (I := I₀) c.curve c.start)
      (curveVelocity (I := I₀) c.curve c.start) = 0 := by
    have hs : Real.sqrt (-G.form (c.curve c.start) (curveVelocity (I := I₀) c.curve c.start)
        (curveVelocity (I := I₀) c.curve c.start)) = 0 := hspeed_zero
    have hnonpos : G.form (c.curve c.start) (curveVelocity (I := I₀) c.curve c.start)
        (curveVelocity (I := I₀) c.curve c.start) ≤ 0 :=
      (hc c.start ⟨le_rfl, c.ordered.le⟩).1.1
    have h0 : -G.form (c.curve c.start) (curveVelocity (I := I₀) c.curve c.start)
        (curveVelocity (I := I₀) c.curve c.start) = 0 :=
      (Real.sqrt_eq_zero (neg_nonneg.2 hnonpos)).1 hs
    have h0' : G.form (c.curve c.start) (curveVelocity (I := I₀) c.curve c.start)
        (curveVelocity (I := I₀) c.curve c.start) = 0 := by linarith
    exact (show ∀ q (hq : c.curve c.start = q), G.form q (curveVelocity (I := I₀) c.curve c.start) (curveVelocity (I := I₀) c.curve c.start) = 0 by rintro _ rfl; exact h0') p c.start_eq
  have hnz_vel : curveVelocity (I := I₀) c.curve c.start ≠ 0 :=
    (hc c.start ⟨le_rfl, c.ordered.le⟩).2
  have hmemA : ∀ t ∈ Icc c.start c.finish, c.curve t ∈ range m.map := by
    intro t ht
    rw [← causalFuture_inter_causalPast_eq strong hA hC]
    constructor
    · refine ⟨p, hp, ?_⟩
      by_cases hts : t = c.start
      · subst hts; rw [c.start_eq]; exact Relation.ReflTransGen.refl
      · have hlt : c.start < t := lt_of_le_of_ne ht.1 (Ne.symm hts)
        have hrel : T.Causal (c.curve c.start) (c.curve t) :=
          Relation.ReflTransGen.single ⟨c.restrict le_rfl ht.2 hlt, hc.restrict le_rfl ht.2 hlt⟩
        rwa [c.start_eq] at hrel
    · refine ⟨q, hq, ?_⟩
      by_cases htf : t = c.finish
      · subst htf; rw [c.finish_eq]; exact Relation.ReflTransGen.refl
      · have hlt : t < c.finish := lt_of_le_of_ne ht.2 htf
        have hrel : T.Causal (c.curve t) (c.curve c.finish) :=
          Relation.ReflTransGen.single ⟨c.restrict ht.1 le_rfl hlt, hc.restrict ht.1 le_rfl hlt⟩
        rwa [c.finish_eq] at hrel
  -- The initial velocity is orthogonal to the unit normal (hence tangent to `S`),
  -- contradicting positive definiteness of the induced Riemannian metric.
  obtain ⟨s, rfl⟩ := hp
  have hu_ex : ∃ u : TangentSpace 𝓘(ℝ, X) s,
      mfderiv 𝓘(ℝ, X) I₀ m.map s u = curveVelocity (I := I₀) c.curve c.start := by
    let u₀ := chartAt X s
    let c₀ := chartAt E (m.map s)
    have hu₀ : u₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) ∞ S := IsManifold.chart_mem_maximalAtlas s
    have hc₀ : c₀ ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas (m.map s)
    have hsu : s ∈ u₀.source := mem_chart_source X s
    have hmc : m.map s ∈ c₀.source := mem_chart_source E (m.map s)
    obtain ⟨W, e, oW, hsW, hW_bd, he_fn, h0e, _het_sub, _he_src, he_sm, he_inv_sm, hder⟩ :=
      m.local_collar dim u₀ c₀ hu₀ hc₀ hsu hmc
    have hrel_open : IsOpen (u₀.source ∩ u₀ ⁻¹' W) :=
      u₀.continuousOn.isOpen_inter_preimage u₀.open_source oW
    obtain ⟨O, oO, hO_pre⟩ := m.embedded.isEmbedding.toIsInducing.isOpen_iff.1 hrel_open
    have hms_O : m.map s ∈ O := by
      change s ∈ m.map ⁻¹' O; rw [hO_pre]; exact ⟨hsu, hsW⟩
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ c.curve c.start :=
      c.smooth c.start ⟨le_rfl, c.ordered.le⟩
    have hps_tgt : c₀ (m.map s) ∈ e.target := by
      have he0 : e (0, u₀ s) = c₀ (m.map s) := by
        simpa [SpacelikeMarking.parameter, u₀.left_inv hsu] using (hder (u₀ s) hsW).1
      rw [← he0]; exact e.map_source h0e
    have h0_val : e.symm (c₀ (m.map s)) = (0, u₀ s) := by
      have he0 : e (0, u₀ s) = c₀ (m.map s) := by
        simpa [SpacelikeMarking.parameter, u₀.left_inv hsu] using (hder (u₀ s) hsW).1
      rw [← he0]; exact e.left_inv h0e
    -- Shrink `W` around `u₀ s` to `W' = {y ∈ W | (0, y) ∈ e.source}` so `e.left_inv` applies cleanly!
    have hW'_open : IsOpen {y ∈ W | (0, y) ∈ e.source} :=
      oW.inter (e.open_source.preimage (continuous_const.prodMk continuous_id))
    have hsW' : u₀ s ∈ {y ∈ W | (0, y) ∈ e.source} := ⟨hsW, h0e⟩
    have hrel'_open : IsOpen (u₀.source ∩ u₀ ⁻¹' {y ∈ W | (0, y) ∈ e.source}) :=
      u₀.continuousOn.isOpen_inter_preimage u₀.open_source hW'_open
    obtain ⟨O', oO', hO'_pre⟩ :=
      (m.embedded.isEmbedding.isInducing.isOpen_iff.1 hrel'_open)
    have _ := oO; have _ := hO_pre; have _ := hms_O
    have hms_O' : m.map s ∈ O' := by
      change s ∈ m.map ⁻¹' O'; rw [hO'_pre]; exact ⟨hsu, hsW'⟩
    have hval : ∀ᶠ t in 𝓝[Icc c.start c.finish] c.start,
        (e.symm (c₀ (c.curve t))).1 = 0 := by
      have ht_O : ∀ᶠ t in 𝓝[Icc c.start c.finish] c.start, c.curve t ∈ O' :=
        hsm.continuousAt.continuousWithinAt.tendsto (by rw [c.start_eq]; exact oO'.mem_nhds hms_O')
      have hc₀_cont : ContinuousAt (c₀ : M → E) (c.curve c.start) := by
        rw [c.start_eq]; exact (contMDiffAt_of_mem_maximalAtlas hc₀ hmc).continuousAt
      have ht_et : ∀ᶠ t in 𝓝[Icc c.start c.finish] c.start, c₀ (c.curve t) ∈ e.target :=
        (hc₀_cont.comp hsm.continuousAt).continuousWithinAt.tendsto
          (show e.target ∈ 𝓝 (c₀ (c.curve c.start)) by rw [c.start_eq]; exact e.open_target.mem_nhds hps_tgt)
      filter_upwards [self_mem_nhdsWithin, ht_O, ht_et] with t ht hO _
      obtain ⟨s', hs'⟩ := hmemA t ht
      have hs'_pre : s' ∈ u₀.source ∩ u₀ ⁻¹' {y ∈ W | (0, y) ∈ e.source} := by
        rw [← hO'_pre]; change m.map s' ∈ O'; rwa [hs']
      have heq_p : c₀ (c.curve t) = e (0, u₀ s') := by
        rw [← hs', he_fn]; simp [SpacelikeCollar.collar, SpacelikeMarking.parameter, u₀.left_inv hs'_pre.1]
      rw [heq_p, e.left_inv hs'_pre.2.2]
    let velE : E := mvfderiv I₀ c₀ (m.map s) (curveVelocity (I := I₀) c.curve c.start)
    let w : ℝ × X := fderiv ℝ (e.symm : E → ℝ × X) (c₀ (m.map s)) velE
    have hderiv_pair : HasDerivAt (fun t => e.symm (c₀ (c.curve t))) w c.start := by
      have hfd_at : DifferentiableAt ℝ (e.symm : E → ℝ × X) (c₀ (c.curve c.start)) := by
        rw [c.start_eq]
        exact (he_inv_sm.contDiffAt (e.open_target.mem_nhds hps_tgt)).differentiableAt (by simp)
      have hc₀_md : MDifferentiableAt I₀ 𝓘(ℝ, E) (c₀ : M → E) (c.curve c.start) := by
        rw [c.start_eq]; exact (contMDiffAt_of_mem_maximalAtlas hc₀ hmc).mdifferentiableAt (by simp)
      have hc_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => c₀ (c.curve t)) c.start :=
        hc₀_md.comp c.start (hsm.mdifferentiableAt (by simp))
      have hchain : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => c₀ (c.curve t)) c.start (1 : ℝ) = velE := by
        have hc := mfderiv_comp_apply c.start hc₀_md (hsm.mdifferentiableAt (by simp)) (1 : ℝ)
        have hstep : ∀ {p : M} (hp : c.curve c.start = p),
            mfderiv I₀ 𝓘(ℝ, E) (c₀ : M → E) (c.curve c.start) (mfderiv 𝓘(ℝ, ℝ) I₀ c.curve c.start (1 : ℝ)) =
              mvfderiv I₀ c₀ p (curveVelocity (I := I₀) c.curve c.start) := by
          intro p hp
          subst hp
          rfl
        exact hc.trans (hstep c.start_eq)
      have h1 : HasDerivAt (fun t => c₀ (c.curve t)) velE c.start := by
        have hhd := (mdifferentiableAt_iff_differentiableAt.1 hc_md).hasFDerivAt
        convert hhd.hasDerivAt using 1
        have hmeq : fderiv ℝ (fun t => c₀ (c.curve t)) c.start (1 : ℝ) =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => c₀ (c.curve t)) c.start (1 : ℝ) :=
          (congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ))
            (mfderiv_eq_fderiv (𝕜 := ℝ) (E := ℝ) (E' := E)
              (f := fun t => c₀ (c.curve t)) (x := c.start))).symm
        exact (hmeq.trans hchain).symm
      have hfd_eq : fderiv ℝ (e.symm : E → ℝ × X) (c₀ (c.curve c.start)) velE = w := by
        rw [c.start_eq]
      exact hfd_eq ▸ hfd_at.hasFDerivAt.comp_hasDerivAt c.start h1
    have hw1 : w.1 = 0 := by
      have hfst := (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.comp_hasDerivAt c.start hderiv_pair
      have hconst : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Icc c.start c.finish) c.start :=
        hasDerivWithinAt_const c.start _ 0
      have h0_fst : (0 : ℝ) = (e.symm (c₀ (c.curve c.start))).1 := by
        rw [c.start_eq, h0_val]
      have hval_eq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[Icc c.start c.finish] c.start]
          fun t => (e.symm (c₀ (c.curve t))).1 :=
        hval.mono fun _ ht => ht.symm
      have hderiv_zero : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) w.1 (Icc c.start c.finish) c.start :=
        hfst.hasDerivWithinAt.congr_of_eventuallyEq hval_eq h0_fst
      have hu : UniqueDiffWithinAt ℝ (Icc c.start c.finish) c.start :=
        uniqueDiffOn_Icc c.ordered c.start ⟨le_rfl, c.ordered.le⟩
      exact (hderiv_zero.derivWithin hu).symm.trans (hconst.derivWithin hu)
    have hvelE : velE = fderiv ℝ (m.parameter u₀ c₀) (u₀ s) w.2 := by
      have hinv_id : ((e : ℝ × X → E) ∘ (e.symm : E → ℝ × X)) =ᶠ[𝓝 (c₀ (m.map s))] id :=
        Filter.mem_of_superset (e.open_target.mem_nhds hps_tgt) fun z hz => e.right_inv hz
      have hd_e : DifferentiableAt ℝ (e : ℝ × X → E) (0, u₀ s) :=
        (he_sm.contDiffAt (e.open_source.mem_nhds h0e)).differentiableAt (by simp)
      have hd_inv : DifferentiableAt ℝ (e.symm : E → ℝ × X) (c₀ (m.map s)) :=
        (he_inv_sm.contDiffAt (e.open_target.mem_nhds hps_tgt)).differentiableAt (by simp)
      have hcomp_eq : fderiv ℝ (e : ℝ × X → E) (0, u₀ s) w = velE := by
        have := congrArg (fun L : E →L[ℝ] E => L velE) hinv_id.fderiv_eq
        rw [fderiv_comp _ (by rw [h0_val]; exact hd_e) hd_inv, h0_val, fderiv_id] at this
        simpa [ContinuousLinearMap.comp_apply, w] using this
      rw [← hcomp_eq, (hder (u₀ s) hsW).2]
      simp [SpacelikeCollar.collarTangent, hw1]
    have hpar_der := (m.coordinates_smooth u₀ c₀ hu₀ hc₀ (hW_bd (u₀ s) hsW).1 (hW_bd (u₀ s) hsW).2).2.2 w.2
    have hvel_eq : mvfderiv I₀ c₀ (m.map s) (curveVelocity (I := I₀) c.curve c.start) =
        mvfderiv I₀ c₀ (m.map s) (mfderiv 𝓘(ℝ, X) I₀ m.map s
          (u₀.left_inv hsu ▸ mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) u₀.symm (u₀ s) w.2)) := by
      have haux : ∀ (s' : S) (hs' : s' = s),
          mvfderiv I₀ c₀ (m.map s') (mfderiv 𝓘(ℝ, X) I₀ m.map s' (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) u₀.symm (u₀ s) w.2)) =
          mvfderiv I₀ c₀ (m.map s) (mfderiv 𝓘(ℝ, X) I₀ m.map s (hs' ▸ mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) u₀.symm (u₀ s) w.2)) := by
        rintro _ rfl; rfl
      exact hvelE.trans (hpar_der.trans (haux (u₀.symm (u₀ s)) (u₀.left_inv hsu)))
    exact ⟨u₀.left_inv hsu ▸ mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) u₀.symm (u₀ s) w.2,
      (AtlasConnection.mvfderiv_chart_isInvertible c₀ hc₀ hmc).injective hvel_eq.symm⟩
  obtain ⟨u, hu⟩ := hu_ex
  have hsp : 0 < G.form (m.map s) (curveVelocity (I := I₀) c.curve c.start)
      (curveVelocity (I := I₀) c.curve c.start) := by
    rw [← hu]
    apply m.spacelike s u
    intro hu0
    apply hnz_vel
    rw [← hu, hu0, map_zero]
  linarith

/-! ### Diamond convexity for open Cauchy neighborhoods -/

/-- A future timelike maximal affine geodesic in a globally hyperbolic spacetime
has no endpoint in the spacetime as its affine parameter tends to `±∞`. -/
theorem timelike_maximalGeodesic_no_limit_atTop
    [T2Space M] (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D)
    (u : TangentBundle I₀ M) (hu : T.FutureTimelikeAt u.1 u.2)
    (J : Set ℝ) (hJ : J ⊆ GeodesicFlow.geodesicTimeDomain D hreg u)
    (hunb : ¬ BddAbove J) (y : M) :
    ¬ Tendsto (fun t : J => GeodesicFlow.maximalGeodesic D hreg u t.1) atTop (𝓝 y) := by
  intro hlim
  have : Nonempty J := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hunb ⟨0, fun x hx => (hemp.false ⟨x, hx⟩).elim⟩
  let γ := GeodesicFlow.maximalGeodesic D hreg u
  have hgeo := (GeodesicFlow.maximalGeodesic_spec D hreg u).1
  have hclosed := (GeodesicExponential.globallyHyperbolic_causal_simplicity strong compact).2
  have hnz : u.2 ≠ 0 := fun hz => by simpa [hz] using hu.1
  have hcau : ∀ {s t : ℝ}, s ∈ GeodesicFlow.geodesicTimeDomain D hreg u →
      t ∈ GeodesicFlow.geodesicTimeDomain D hreg u → s ≤ t → T.Causal (γ s) (γ t) :=
    fun hs ht st => GeodesicFlow.geodesic_causal_between D hreg T met u ⟨hu.1.le, hu.2.le⟩ hnz hs ht st
  let t₀ : J := Classical.choice inferInstance
  have hle_y : ∀ t : J, t₀ ≤ t → T.Causal (γ t.1) y := by
    intro t _
    have hpair : Tendsto (fun s : J => (γ t.1, γ s.1)) atTop (𝓝 (γ t.1, y)) :=
      tendsto_const_nhds.prodMk_nhds hlim
    have hev : ∀ᶠ s : J in atTop, T.Causal (γ t.1) (γ s.1) := by
      filter_upwards [eventually_ge_atTop t] with s hts
      exact hcau (hJ t.2) (hJ s.2) hts
    exact hclosed.mem_of_tendsto hpair hev
  have hfin : GeodesicExponential.timeSeparation T (γ t₀.1) y ≠ ⊤ :=
    GeodesicExponential.globallyHyperbolic_timeSeparation_finite strong compact (γ t₀.1) y
  let spd : ℝ := Real.sqrt (-G.form u.1 u.2 u.2)
  have hspd_pos : 0 < spd := Real.sqrt_pos.2 (neg_pos.2 hu.1)
  have hbound : ∀ t : J, t₀.1 < t.1 →
      ENNReal.ofReal ((t.1 - t₀.1) * spd) ≤ GeodesicExponential.timeSeparation T (γ t₀.1) y := by
    intro t hlt
    have hsm : ∀ s ∈ Icc t₀.1 t.1, ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ γ s := by
      intro s hs
      have hsJ : s ∈ GeodesicFlow.geodesicTimeDomain D hreg u :=
        (GeodesicFlow.geodesicTimeDomain_interval D hreg u).out (hJ t₀.2) (hJ t.2) hs
      exact (hgeo.1.contMDiffAt ((GeodesicFlow.geodesicTimeDomain_open D hreg u).mem_nhds hsJ))
    let piece : SmoothCurvePiece I₀ (γ t₀.1) (γ t.1) :=
      { start := t₀.1, finish := t.1, ordered := hlt, curve := γ
        start_eq := rfl, finish_eq := rfl, smooth := hsm }
    have hpt : piece.IsFutureCausal T := fun s hs => by
      have hsJ : s ∈ GeodesicFlow.geodesicTimeDomain D hreg u :=
        (GeodesicFlow.geodesicTimeDomain_interval D hreg u).out (hJ t₀.2) (hJ t.2) hs
      have hft := (GeodesicFlow.geodesic_future_timelike D hreg T met u hu).2 s hsJ
      exact ⟨⟨hft.1.le, hft.2.le⟩, GeodesicFlow.geodesic_velocity_nonzero D hreg u hnz hsJ⟩
    have hlen : piece.properTime G = (t.1 - t₀.1) * spd := by
      have hconst : ∀ s ∈ Icc t₀.1 t.1, piece.properTimeSpeed G s = spd := by
        intro s hs
        have hsJ : s ∈ GeodesicFlow.geodesicTimeDomain D hreg u :=
          (GeodesicFlow.geodesicTimeDomain_interval D hreg u).out (hJ t₀.2) (hJ t.2) hs
        have he := GeodesicFlow.geodesic_energy D hreg met u hsJ
        rw [SmoothCurvePiece.properTimeSpeed]; dsimp only [piece, spd]; rw [he]
      calc piece.properTime G
          = ∫ _ in t₀.1..t.1, spd := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le hlt.le] at hs
            exact hconst s hs
        _ = (t.1 - t₀.1) * spd := by simp
    have hsep1 := GeodesicExponential.length_le_timeSeparation (piece.asChain hpt)
    rw [piece.length_asChain hpt, hlen] at hsep1
    have hsep2 : GeodesicExponential.timeSeparation T (γ t₀.1) (γ t.1) ≤
        GeodesicExponential.timeSeparation T (γ t₀.1) y :=
      GeodesicExponential.timeSeparation_mono_right (hle_y t hlt.le)
    exact hsep1.trans hsep2
  let Mbound : ℝ := (GeodesicExponential.timeSeparation T (γ t₀.1) y).toReal
  have hlarge : ∃ t : J, t₀.1 + (Mbound + 1) / spd < t.1 := by
    by_contra! hle
    exact hunb ⟨t₀.1 + (Mbound + 1) / spd, fun x hx => hle ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hlarge
  have hlt : t₀.1 < t.1 := lt_trans (lt_add_of_pos_right _ (by positivity)) ht
  have hb := hbound t hlt
  have hle_real : (t.1 - t₀.1) * spd ≤ Mbound := by
    have := ENNReal.toReal_mono hfin hb
    simpa [Mbound, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.2 hlt.le) hspd_pos.le)] using this
  have hgt : Mbound + 1 < (t.1 - t₀.1) * spd := by
    have := mul_lt_mul_of_pos_right (show (Mbound + 1) / spd < t.1 - t₀.1 by linarith) hspd_pos
    simpa [div_mul_cancel₀ _ hspd_pos.ne'] using this
  linarith

/-- Dual past version of `timelike_maximalGeodesic_no_limit_atTop`. -/
theorem timelike_maximalGeodesic_no_limit_atBot
    [T2Space M] (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D)
    (u : TangentBundle I₀ M) (hu : T.FutureTimelikeAt u.1 u.2)
    (J : Set ℝ) (hJ : J ⊆ GeodesicFlow.geodesicTimeDomain D hreg u)
    (hunb : ¬ BddBelow J) (y : M) :
    ¬ Tendsto (fun t : J => GeodesicFlow.maximalGeodesic D hreg u t.1) atBot (𝓝 y) := by
  intro hlim
  have : Nonempty J := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hunb ⟨0, fun x hx => (hemp.false ⟨x, hx⟩).elim⟩
  let γ := GeodesicFlow.maximalGeodesic D hreg u
  have hgeo := (GeodesicFlow.maximalGeodesic_spec D hreg u).1
  have hclosed := (GeodesicExponential.globallyHyperbolic_causal_simplicity strong compact).2
  have hnz : u.2 ≠ 0 := fun hz => by simpa [hz] using hu.1
  have hcau : ∀ {s t : ℝ}, s ∈ GeodesicFlow.geodesicTimeDomain D hreg u →
      t ∈ GeodesicFlow.geodesicTimeDomain D hreg u → s ≤ t → T.Causal (γ s) (γ t) :=
    fun hs ht st => GeodesicFlow.geodesic_causal_between D hreg T met u ⟨hu.1.le, hu.2.le⟩ hnz hs ht st
  let t₀ : J := Classical.choice inferInstance
  have hy_le : ∀ t : J, t ≤ t₀ → T.Causal y (γ t.1) := by
    intro t _
    have hpair : Tendsto (fun s : J => (γ s.1, γ t.1)) atBot (𝓝 (y, γ t.1)) :=
      hlim.prodMk_nhds tendsto_const_nhds
    have hev : ∀ᶠ s : J in atBot, T.Causal (γ s.1) (γ t.1) := by
      filter_upwards [eventually_le_atBot t] with s hst
      exact hcau (hJ s.2) (hJ t.2) hst
    exact hclosed.mem_of_tendsto hpair hev
  have hfin : GeodesicExponential.timeSeparation T y (γ t₀.1) ≠ ⊤ :=
    GeodesicExponential.globallyHyperbolic_timeSeparation_finite strong compact y (γ t₀.1)
  let spd : ℝ := Real.sqrt (-G.form u.1 u.2 u.2)
  have hspd_pos : 0 < spd := Real.sqrt_pos.2 (neg_pos.2 hu.1)
  have hbound : ∀ t : J, t.1 < t₀.1 →
      ENNReal.ofReal ((t₀.1 - t.1) * spd) ≤ GeodesicExponential.timeSeparation T y (γ t₀.1) := by
    intro t hlt
    have hsm : ∀ s ∈ Icc t.1 t₀.1, ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ γ s := by
      intro s hs
      have hsJ : s ∈ GeodesicFlow.geodesicTimeDomain D hreg u :=
        (GeodesicFlow.geodesicTimeDomain_interval D hreg u).out (hJ t.2) (hJ t₀.2) hs
      exact (hgeo.1.contMDiffAt ((GeodesicFlow.geodesicTimeDomain_open D hreg u).mem_nhds hsJ))
    let piece : SmoothCurvePiece I₀ (γ t.1) (γ t₀.1) :=
      { start := t.1, finish := t₀.1, ordered := hlt, curve := γ
        start_eq := rfl, finish_eq := rfl, smooth := hsm }
    have hpt : piece.IsFutureCausal T := fun s hs => by
      have hsJ : s ∈ GeodesicFlow.geodesicTimeDomain D hreg u :=
        (GeodesicFlow.geodesicTimeDomain_interval D hreg u).out (hJ t.2) (hJ t₀.2) hs
      have hft := (GeodesicFlow.geodesic_future_timelike D hreg T met u hu).2 s hsJ
      exact ⟨⟨hft.1.le, hft.2.le⟩, GeodesicFlow.geodesic_velocity_nonzero D hreg u hnz hsJ⟩
    have hlen : piece.properTime G = (t₀.1 - t.1) * spd := by
      calc piece.properTime G
          = ∫ _ in t.1..t₀.1, spd := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le hlt.le] at hs
            have hsJ : s ∈ GeodesicFlow.geodesicTimeDomain D hreg u :=
              (GeodesicFlow.geodesicTimeDomain_interval D hreg u).out (hJ t.2) (hJ t₀.2) hs
            have he := GeodesicFlow.geodesic_energy D hreg met u hsJ
            change Real.sqrt (-G.form (γ s) (curveVelocity (I := I₀) γ s) (curveVelocity (I := I₀) γ s)) = spd
            rw [he]
        _ = (t₀.1 - t.1) * spd := by simp
    have hsep1 := GeodesicExponential.length_le_timeSeparation (piece.asChain hpt)
    rw [piece.length_asChain hpt, hlen] at hsep1
    have hsep2 : GeodesicExponential.timeSeparation T (γ t.1) (γ t₀.1) ≤
        GeodesicExponential.timeSeparation T y (γ t₀.1) :=
      GeodesicExponential.timeSeparation_mono_left (hy_le t hlt.le)
    exact hsep1.trans hsep2
  let Mbound : ℝ := (GeodesicExponential.timeSeparation T y (γ t₀.1)).toReal
  have hlarge : ∃ t : J, t.1 < t₀.1 - (Mbound + 1) / spd := by
    by_contra! hge
    exact hunb ⟨t₀.1 - (Mbound + 1) / spd, fun x hx => hge ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hlarge
  have hlt : t.1 < t₀.1 := lt_trans ht (sub_lt_self _ (by positivity))
  have hb := hbound t hlt
  have hle_real : (t₀.1 - t.1) * spd ≤ Mbound := by
    have := ENNReal.toReal_mono hfin hb
    simpa [Mbound, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.2 hlt.le) hspd_pos.le)] using this
  have hgt : Mbound + 1 < (t₀.1 - t.1) * spd := by
    have := mul_lt_mul_of_pos_right (show (Mbound + 1) / spd < t₀.1 - t.1 by linarith) hspd_pos
    simpa [div_mul_cancel₀ _ hspd_pos.ne'] using this
  linarith

/-- Any connected component `J` of `geodesicTimeDomain ∩ γ⁻¹' U` for a future
timelike maximal geodesic in a globally hyperbolic spacetime is endpoint-free in `U`. -/
theorem timelike_maximalGeodesic_component_endpointFree
    [T2Space M] (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D)
    (u : TangentBundle I₀ M) (hu : T.FutureTimelikeAt u.1 u.2)
    {U : Set M} (oU : IsOpen U) {t₀ : ℝ}
    (ht₀ : t₀ ∈ GeodesicFlow.geodesicTimeDomain D hreg u ∩
      GeodesicFlow.maximalGeodesic D hreg u ⁻¹' U) :
    let J₀ := GeodesicFlow.geodesicTimeDomain D hreg u
    let γ := GeodesicFlow.maximalGeodesic D hreg u
    let J := connectedComponentIn (J₀ ∩ γ ⁻¹' U) t₀
    EndpointFreeOn γ J U := by
  intro J₀ γ J y hyU
  have oS : IsOpen (J₀ ∩ γ ⁻¹' U) :=
    (GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.continuousOn.isOpen_inter_preimage
      (GeodesicFlow.geodesicTimeDomain_open D hreg u) oU
  have hJsub : J ⊆ J₀ ∩ γ ⁻¹' U := connectedComponentIn_subset _ _
  have hJsub₀ : J ⊆ J₀ := fun _ ht => (hJsub ht).1
  have hJne : J.Nonempty := ⟨t₀, mem_connectedComponentIn ht₀⟩
  have : Nonempty J := ⟨⟨t₀, mem_connectedComponentIn ht₀⟩⟩
  have : Nonempty J := ⟨⟨t₀, mem_connectedComponentIn ht₀⟩⟩
  have oJ : IsOpen J := oS.connectedComponentIn
  have ordJ : J.OrdConnected := (isPreconnected_connectedComponentIn).ordConnected
  have hnz : u.2 ≠ 0 := fun hz => by simpa [hz] using hu.1
  constructor
  · by_cases hbb : BddBelow J
    · intro hlim
      let a := sInf J
      have ha_cl : a ∈ closure J := csInf_mem_closure' hJne hbb
      have ha_cl₀ : a ∈ closure J₀ := closure_mono hJsub₀ ha_cl
      have ha_notJ : a ∉ J := fun haJ => by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 oJ a haJ
        have hlt : a - δ / 2 ∈ J := hball (by simp [abs_of_pos hδ]; linarith)
        linarith [csInf_le hbb hlt]
      have hnhds : Tendsto γ (𝓝[J] a) (𝓝 y) := by
        rw [tendsto_iff_forall_eventually_mem]
        intro W hW
        have hbot := hlim.eventually hW
        obtain ⟨t₁, ht₁⟩ := eventually_atBot.1 hbot
        have hlt : a < t₁.1 := lt_of_le_of_ne (csInf_le hbb t₁.2) fun heq => ha_notJ (heq ▸ t₁.2)
        refine Metric.mem_nhdsWithin_iff.2 ⟨t₁.1 - a, sub_pos.2 hlt, ?_⟩
        intro x ⟨hxball, hxJ⟩
        have hxle : x ≤ t₁.1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hxball
          linarith [(abs_lt.1 hxball).2]
        exact ht₁ ⟨x, hxJ⟩ hxle
      by_cases ha₀ : a ∈ J₀
      · have hcont := ((GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.continuousOn.continuousAt
          ((GeodesicFlow.geodesicTimeDomain_open D hreg u).mem_nhds ha₀)).continuousWithinAt (s := J)
        have hlim2 : Tendsto γ (𝓝[J] a) (𝓝 (γ a)) := hcont
        have : (𝓝[J] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ha_cl
        have hyeq : γ a = y := tendsto_nhds_unique hlim2 hnhds
        have haS : a ∈ J₀ ∩ γ ⁻¹' U := ⟨ha₀, by change γ a ∈ U; rwa [hyeq]⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 oS a haS
        have hconn : IsConnected (Metric.ball a δ) := (convex_ball a δ).isConnected ⟨a, Metric.mem_ball_self hδ⟩
        have hsub : Metric.ball a δ ⊆ J := by
          have : (Metric.ball a δ ∩ J).Nonempty := by
            have := mem_closure_iff.1 ha_cl (Metric.ball a δ) Metric.isOpen_ball (Metric.mem_ball_self hδ)
            exact this
          obtain ⟨w, hwB, hwJ⟩ := this
          exact (hconn.isPreconnected.subset_connectedComponentIn hwB hball).trans_eq
            (connectedComponentIn_eq hwJ).symm
        exact ha_notJ (hsub (Metric.mem_ball_self hδ))
      · let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
        obtain ⟨K, hKcpt, hKnhds⟩ := exists_compact_mem_nhds y
        have hesc := GeodesicFlow.geodesic_causal_base_escape (T := T) D hreg met strong u
          ⟨hu.1.le, hu.2.le⟩ hnz ha_cl₀ ha₀ hKcpt
        have : (𝓝[J] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ha_cl
        have hbad : ∀ᶠ t in 𝓝[J] a, False := by
          filter_upwards [hesc.filter_mono (nhdsWithin_mono a hJsub₀), hnhds hKnhds] with _ h1 h2
          exact h1 h2
        exact hbad.exists.elim fun _ h => h
    · exact timelike_maximalGeodesic_no_limit_atBot strong compact D hreg met u hu J hJsub₀ hbb y
  · by_cases hba : BddAbove J
    · intro hlim
      let b := sSup J
      have hb_cl : b ∈ closure J := csSup_mem_closure' hJne hba
      have hb_cl₀ : b ∈ closure J₀ := closure_mono hJsub₀ hb_cl
      have hb_notJ : b ∉ J := fun hbJ => by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 oJ b hbJ
        have hgt : b + δ / 2 ∈ J := hball (by simp [abs_of_pos hδ]; linarith)
        linarith [le_csSup hba hgt]
      have hnhds : Tendsto γ (𝓝[J] b) (𝓝 y) := by
        rw [tendsto_iff_forall_eventually_mem]
        intro W hW
        obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hlim.eventually hW)
        have hlt : t₁.1 < b := lt_of_le_of_ne (le_csSup hba t₁.2) fun heq => hb_notJ (heq.symm ▸ t₁.2)
        refine Metric.mem_nhdsWithin_iff.2 ⟨b - t₁.1, sub_pos.2 hlt, ?_⟩
        intro x ⟨hxball, hxJ⟩
        have hxge : t₁.1 ≤ x := by
          rw [Metric.mem_ball, Real.dist_eq] at hxball
          linarith [(abs_lt.1 hxball).1]
        exact ht₁ ⟨x, hxJ⟩ hxge
      by_cases hb₀ : b ∈ J₀
      · have hcont := ((GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.continuousOn.continuousAt
          ((GeodesicFlow.geodesicTimeDomain_open D hreg u).mem_nhds hb₀)).continuousWithinAt (s := J)
        have hlim2 : Tendsto γ (𝓝[J] b) (𝓝 (γ b)) := hcont
        have : (𝓝[J] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hb_cl
        have hyeq : γ b = y := tendsto_nhds_unique hlim2 hnhds
        have hbS : b ∈ J₀ ∩ γ ⁻¹' U := ⟨hb₀, by change γ b ∈ U; rwa [hyeq]⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 oS b hbS
        have hconn : IsConnected (Metric.ball b δ) := (convex_ball b δ).isConnected ⟨b, Metric.mem_ball_self hδ⟩
        obtain ⟨w, hwB, hwJ⟩ := mem_closure_iff.1 hb_cl (Metric.ball b δ) Metric.isOpen_ball (Metric.mem_ball_self hδ)
        have hsub : Metric.ball b δ ⊆ J :=
          (hconn.isPreconnected.subset_connectedComponentIn hwB hball).trans_eq
            (connectedComponentIn_eq hwJ).symm
        exact hb_notJ (hsub (Metric.mem_ball_self hδ))
      · let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
        obtain ⟨K, hKcpt, hKnhds⟩ := exists_compact_mem_nhds y
        have hesc := GeodesicFlow.geodesic_causal_base_escape (T := T) D hreg met strong u
          ⟨hu.1.le, hu.2.le⟩ hnz hb_cl₀ hb₀ hKcpt
        have : (𝓝[J] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hb_cl
        have hbad : ∀ᶠ t in 𝓝[J] b, False := by
          filter_upwards [hesc.filter_mono (nhdsWithin_mono b hJsub₀), hnhds hKnhds] with _ h1 h2
          exact h1 h2
        exact hbad.exists.elim fun _ h => h
    · exact timelike_maximalGeodesic_no_limit_atTop strong compact D hreg met u hu J hJsub₀ hba y

/-- Chronological past diamond convexity inside an open Cauchy neighborhood:
if `p ∈ U ∩ I⁺(A)` and `q ∈ I⁻(p) ∩ I⁺(A)`, then `q ∈ U`. -/
theorem mem_of_chronological_between_future
    [T2Space M] (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    {A U : Set M} (hA : CauchySplitting.Achronal T A) (oU : IsOpen U) (hCU : T.IsCauchyOn A U)
    {p q : M} (hpU : p ∈ U) (_ : p ∈ T.chronologicalFuture A)
    (hqF : q ∈ T.chronologicalFuture A) (hqp : T.Chronological q p) :
    q ∈ U := by
  have hne : q ≠ p := GeodesicExponential.stronglyCausal_chronological_ne strong hqp
  obtain ⟨D, met, tor, c, hc, gc, hmax⟩ :=
    GeodesicExponential.avez_seifert strong hqp.causal hne (compact q p)
  have hreg := G.toPseudoRiemannianMetric.compatible_torsionFree_smooth D met tor
  have hpos : 0 < c.properTime G := by
    have hsep := GeodesicExponential.chronological_positive_distance hqp
    obtain ⟨_, _, _, c', hc', gc', heq⟩ :=
      GeodesicExponential.avez_seifert_timeSeparation strong hqp.causal hne (compact q p)
    have hle := hmax (c'.asChain hc')
    rw [c'.length_asChain hc'] at hle
    rw [heq] at hsep
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.1 hsep) hle
  have htim : c.IsFutureTimelike T := c.timelike_of_affine_positive_length met gc hc hpos
  let u : TangentBundle I₀ M := ⟨c.curve c.start, curveVelocity (I := I₀) c.curve c.start⟩
  have hu : T.FutureTimelikeAt u.1 u.2 :=
    let h := htim.2 c.start ⟨le_rfl, c.ordered.le⟩; ⟨h.1, h.2⟩
  let γ := GeodesicFlow.maximalGeodesic D hreg u
  let J₀ := GeodesicFlow.geodesicTimeDomain D hreg u
  let L : ℝ := c.finish - c.start
  have hLpos : 0 < L := sub_pos.2 c.ordered
  obtain ⟨a, b, ha, hb, hgeo_ab⟩ := gc
  let γs : ℝ → M := c.curve ∘ fun t : ℝ => (1 : ℝ) * t + c.start
  have hgeo_s : GeodesicExponential.IsGeodesicOn D γs (Ioo (a - c.start) (b - c.start)) :=
    hgeo_ab.affine_comp isOpen_Ioo isOpen_Ioo 1 c.start (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hinit : GeodesicFlow.tangentLift (E := E) γs 0 = u := by
    apply TotalSpace.ext
    · simp [GeodesicFlow.tangentLift, γs, u]
    · refine heq_of_eq ?_
      change curveVelocity (I := I₀) γs 0 = u.2
      have h10 : (1 : ℝ) * 0 + c.start = c.start := by ring
      have hcv := curveVelocity_affine_comp (γ := c.curve) (a := 1) (b := c.start) (t := 0)
        (by rw [h10]; exact (c.smooth c.start ⟨le_rfl, c.ordered.le⟩).mdifferentiableAt (by simp))
      rw [h10, one_smul] at hcv
      exact hcv
  have h0mem : (0 : ℝ) ∈ Ioo (a - c.start) (b - c.start) := ⟨by linarith, by linarith [c.ordered]⟩
  have hLmem : L ∈ Ioo (a - c.start) (b - c.start) := ⟨by linarith [c.ordered], by linarith⟩
  obtain ⟨hsub_dom, heq_dom⟩ :=
    GeodesicFlow.maximalGeodesic_maximal D hreg u isOpen_Ioo ordConnected_Ioo h0mem hgeo_s hinit
  have hγ0 : γ 0 = q := by simpa [γs, c.start_eq] using heq_dom h0mem
  have hγL : γ L = p := by simpa [γs, L, c.finish_eq] using heq_dom hLmem
  have hLS : L ∈ J₀ ∩ γ ⁻¹' U := ⟨hsub_dom hLmem, by change γ L ∈ U; rwa [hγL]⟩
  let J := connectedComponentIn (J₀ ∩ γ ⁻¹' U) L
  have hJne : J.Nonempty := ⟨L, mem_connectedComponentIn hLS⟩
  have oJ : IsOpen J := ((GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.continuousOn.isOpen_inter_preimage
    (GeodesicFlow.geodesicTimeDomain_open D hreg u) oU).connectedComponentIn
  have ordJ : J.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  have hJsub : J ⊆ J₀ ∩ γ ⁻¹' U := connectedComponentIn_subset _ _
  have htimJ : T.IsFutureTimelikeCurveOn J γ := by
    refine ⟨(GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.mono (fun _ h => (hJsub h).1), ?_⟩
    intro t ht
    exact (GeodesicFlow.geodesic_future_timelike D hreg T met u hu).2 t (hJsub ht).1
  have hfree : EndpointFreeOn γ J U :=
    timelike_maximalGeodesic_component_endpointFree strong compact D hreg met u hu oU hLS
  obtain ⟨r, ⟨hrJ, hrA⟩, _⟩ := hCU.2 J hJne oJ ordJ γ htimJ (fun _ ht => (hJsub ht).2) hfree
  have hnz : u.2 ≠ 0 := fun hz => by simpa [hz] using hu.1
  have h0J : (0 : ℝ) ∈ J := by
    by_contra h0not
    have h0r : 0 < r := by
      by_contra! hrle
      exact h0not (ordJ.out hrJ (mem_connectedComponentIn hLS) ⟨hrle, hLpos.le⟩)
    have hqr : T.Chronological q (γ r) := by
      rw [← hγ0]
      have hsm : ∀ s ∈ Icc (0 : ℝ) r, ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ γ s := fun s hs =>
        (GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.contMDiffAt
          ((GeodesicFlow.geodesicTimeDomain_open D hreg u).mem_nhds
            ((GeodesicFlow.geodesicTimeDomain_interval D hreg u).out (hsub_dom h0mem) (hJsub hrJ).1 hs))
      let pc : SmoothCurvePiece I₀ (γ 0) (γ r) :=
        { start := 0, finish := r, ordered := h0r, curve := γ
          start_eq := rfl, finish_eq := rfl, smooth := hsm }
      exact Relation.TransGen.single ⟨pc, ⟨fun s hs => (hsm s hs).contMDiffWithinAt, fun s hs => by
        have hsJ := (GeodesicFlow.geodesicTimeDomain_interval D hreg u).out (hsub_dom h0mem) (hJsub hrJ).1 hs
        have hft := (GeodesicFlow.geodesic_future_timelike D hreg T met u hu).2 s hsJ
        exact ⟨hft.1, hft.2⟩⟩⟩
    obtain ⟨a₀, ha₀, ha₀q⟩ := hqF
    exact hA a₀ ha₀ (γ r) hrA (ha₀q.trans hqr)
  have hmem := (hJsub h0J).2
  change γ 0 ∈ U at hmem
  rwa [hγ0] at hmem

/-- Causal past diamond convexity: if `U` is open with achronal Cauchy hypersurface `A`,
then for every `p ∈ U ∩ J⁺(A)` we have `J⁻(p) ∩ J⁺(A) ⊆ U`. -/
theorem causalPast_inter_cauchyFuture_subset
    [T2Space M] [SigmaCompactSpace M]
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    {A U : Set M} (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ)
    (oU : IsOpen U) (hCU : T.IsCauchyOn A U)
    {p q : M} (hpU : p ∈ U) (hqF : q ∈ T.causalFuture A) (hqp : T.Causal q p) :
    q ∈ U := by
  rw [causalFuture_eq_union_chronologicalFuture strong hA hC] at hqF
  rcases hqF with hqA | hqI
  · exact hCU.1 hqA
  · obtain ⟨p', hp'U, hpp'⟩ :=
      mem_closure_iff.1 (T.self_mem_closure_chronological p).1 U oU hpU
    have hqp' : T.Chronological q p' := hqp.trans_chronological hpp'
    have hp'F : p' ∈ T.chronologicalFuture A := by
      obtain ⟨a, ha, haq⟩ := hqI
      exact ⟨a, ha, haq.trans hqp'⟩
    exact mem_of_chronological_between_future strong compact hA oU hCU hp'U hp'F hqI hqp'

/-- Dual future diamond convexity: for every `p ∈ U ∩ J⁻(A)`, `J⁺(p) ∩ J⁻(A) ⊆ U`. -/
theorem causalFuture_inter_cauchyPast_subset
    [T2Space M] [SigmaCompactSpace M]
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    {A U : Set M} (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ)
    (oU : IsOpen U) (hCU : T.IsCauchyOn A U)
    {p q : M} (hpU : p ∈ U) (hqP : q ∈ T.causalPast A) (hpq : T.Causal p q) :
    q ∈ U := by
  rw [causalPast_eq_union_chronologicalPast strong hA hC] at hqP
  rcases hqP with hqA | hqI
  · exact hCU.1 hqA
  · -- Pick `p' ∈ U ∩ I⁻(p)` and maximize from `p'` to `q`.
    obtain ⟨p', hp'U, hp'p⟩ :=
      mem_closure_iff.1 (T.self_mem_closure_chronological p).2 U oU hpU
    have hp'q : T.Chronological p' q := hp'p.trans_causal hpq
    have hp'P : p' ∈ T.chronologicalPast A := by
      obtain ⟨b, hb, hqb⟩ := hqI
      exact ⟨b, hb, hp'q.trans hqb⟩
    have hne : p' ≠ q := GeodesicExponential.stronglyCausal_chronological_ne strong hp'q
    obtain ⟨D, met, tor, c, hc, gc, hmax⟩ :=
      GeodesicExponential.avez_seifert strong hp'q.causal hne (compact p' q)
    have hreg := G.toPseudoRiemannianMetric.compatible_torsionFree_smooth D met tor
    have hpos : 0 < c.properTime G := by
      have hsep := GeodesicExponential.chronological_positive_distance hp'q
      obtain ⟨_, _, _, c', hc', gc', heq⟩ :=
        GeodesicExponential.avez_seifert_timeSeparation strong hp'q.causal hne (compact p' q)
      have hle := hmax (c'.asChain hc')
      rw [c'.length_asChain hc'] at hle
      rw [heq] at hsep
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.1 hsep) hle
    have htim : c.IsFutureTimelike T := c.timelike_of_affine_positive_length met gc hc hpos
    let u : TangentBundle I₀ M := ⟨c.curve c.start, curveVelocity (I := I₀) c.curve c.start⟩
    have hu : T.FutureTimelikeAt u.1 u.2 :=
      let h := htim.2 c.start ⟨le_rfl, c.ordered.le⟩; ⟨h.1, h.2⟩
    let γ := GeodesicFlow.maximalGeodesic D hreg u
    let J₀ := GeodesicFlow.geodesicTimeDomain D hreg u
    let L : ℝ := c.finish - c.start
    have hLpos : 0 < L := sub_pos.2 c.ordered
    obtain ⟨a, b, ha, hb, hgeo_ab⟩ := gc
    let γs : ℝ → M := c.curve ∘ fun t : ℝ => (1 : ℝ) * t + c.start
    have hgeo_s : GeodesicExponential.IsGeodesicOn D γs (Ioo (a - c.start) (b - c.start)) :=
      hgeo_ab.affine_comp isOpen_Ioo isOpen_Ioo 1 c.start (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hinit : GeodesicFlow.tangentLift (E := E) γs 0 = u := by
      apply TotalSpace.ext
      · simp [GeodesicFlow.tangentLift, γs, u]
      · refine heq_of_eq ?_
        change curveVelocity (I := I₀) γs 0 = u.2
        have h10 : (1 : ℝ) * 0 + c.start = c.start := by ring
        have hcv := curveVelocity_affine_comp (γ := c.curve) (a := 1) (b := c.start) (t := 0)
          (by rw [h10]; exact (c.smooth c.start ⟨le_rfl, c.ordered.le⟩).mdifferentiableAt (by simp))
        rw [h10, one_smul] at hcv
        exact hcv
    have h0mem : (0 : ℝ) ∈ Ioo (a - c.start) (b - c.start) := ⟨by linarith, by linarith [c.ordered]⟩
    have hLmem : L ∈ Ioo (a - c.start) (b - c.start) := ⟨by linarith [c.ordered], by linarith⟩
    obtain ⟨hsub_dom, heq_dom⟩ :=
      GeodesicFlow.maximalGeodesic_maximal D hreg u isOpen_Ioo ordConnected_Ioo h0mem hgeo_s hinit
    have hγ0 : γ 0 = p' := by simpa [γs, c.start_eq] using heq_dom h0mem
    have hγL : γ L = q := by simpa [γs, L, c.finish_eq] using heq_dom hLmem
    have h0S : (0 : ℝ) ∈ J₀ ∩ γ ⁻¹' U := ⟨hsub_dom h0mem, by change γ 0 ∈ U; rwa [hγ0]⟩
    let J := connectedComponentIn (J₀ ∩ γ ⁻¹' U) 0
    have hJne : J.Nonempty := ⟨0, mem_connectedComponentIn h0S⟩
    have oJ : IsOpen J := ((GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.continuousOn.isOpen_inter_preimage
      (GeodesicFlow.geodesicTimeDomain_open D hreg u) oU).connectedComponentIn
    have ordJ : J.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
    have hJsub : J ⊆ J₀ ∩ γ ⁻¹' U := connectedComponentIn_subset _ _
    have htimJ : T.IsFutureTimelikeCurveOn J γ :=
      ⟨(GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.mono (fun _ h => (hJsub h).1),
        fun t ht => (GeodesicFlow.geodesic_future_timelike D hreg T met u hu).2 t (hJsub ht).1⟩
    have hfree : EndpointFreeOn γ J U :=
      timelike_maximalGeodesic_component_endpointFree strong compact D hreg met u hu oU h0S
    obtain ⟨r, ⟨hrJ, hrA⟩, _⟩ := hCU.2 J hJne oJ ordJ γ htimJ (fun _ ht => (hJsub ht).2) hfree
    have hLJ : L ∈ J := by
      by_contra hLnot
      have hrL : r < L := by
        by_contra! hrge
        exact hLnot (ordJ.out (mem_connectedComponentIn h0S) hrJ ⟨hLpos.le, hrge⟩)
      have hrq : T.Chronological (γ r) q := by
        rw [← hγL]
        have hsm : ∀ s ∈ Icc r L, ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ γ s := fun s hs =>
          (GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.contMDiffAt
            ((GeodesicFlow.geodesicTimeDomain_open D hreg u).mem_nhds
              ((GeodesicFlow.geodesicTimeDomain_interval D hreg u).out (hJsub hrJ).1 (hsub_dom hLmem) hs))
        let pc : SmoothCurvePiece I₀ (γ r) (γ L) :=
          { start := r, finish := L, ordered := hrL, curve := γ
            start_eq := rfl, finish_eq := rfl, smooth := hsm }
        exact Relation.TransGen.single ⟨pc, ⟨fun s hs => (hsm s hs).contMDiffWithinAt, fun s hs => by
          have hsJ := (GeodesicFlow.geodesicTimeDomain_interval D hreg u).out (hJsub hrJ).1 (hsub_dom hLmem) hs
          have hft := (GeodesicFlow.geodesic_future_timelike D hreg T met u hu).2 s hsJ
          exact ⟨hft.1, hft.2⟩⟩⟩
      obtain ⟨b₀, hb₀, hqb₀⟩ := hqI
      exact hA (γ r) hrA b₀ hb₀ (hrq.trans hqb₀)
    have hmem := (hJsub hLJ).2
    change γ L ∈ U at hmem
    rwa [hγL] at hmem

/-- Every causal diamond between two points of an open Cauchy neighborhood stays inside it. -/
theorem causalDiamond_subset_of_cauchy_open
    [T2Space M] [SigmaCompactSpace M]
    (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    {A U : Set M} (hA : CauchySplitting.Achronal T A) (hC : T.IsCauchyOn A univ)
    (oU : IsOpen U) (hCU : T.IsCauchyOn A U)
    {p q : M} (hpU : p ∈ U) (hqU : q ∈ U) :
    T.causalDiamond p q ⊆ U := by
  intro x ⟨hpx, hxq⟩
  rcases mem_or_chronological_of_cauchy strong hC x with hxA | hxF | hxP
  · exact hCU.1 hxA
  · exact causalPast_inter_cauchyFuture_subset strong compact hA hC oU hCU hqU
      (Or.inr hxF |> fun h => (causalFuture_eq_union_chronologicalFuture strong hA hC).symm ▸ h) hxq
  · exact causalFuture_inter_cauchyPast_subset strong compact hA hC oU hCU hpU
      (Or.inr hxP |> fun h => (causalPast_eq_union_chronologicalPast strong hA hC).symm ▸ h) hpx

end

end TruthMines.Core.Geometry.Lorentzian.MGHD
