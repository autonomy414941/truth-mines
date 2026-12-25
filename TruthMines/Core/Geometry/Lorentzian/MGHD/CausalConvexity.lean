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
  have oJ₀ : IsOpen J₀ := GeodesicFlow.geodesicTimeDomain_open D hreg u
  have ordJ₀ : J₀.OrdConnected := GeodesicFlow.geodesicTimeDomain_interval D hreg u
  have hcf : ContinuousOn γ J₀ := (GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.continuousOn
  have hnz : u.2 ≠ 0 := fun hz => by simpa [hz] using hu.1
  have hend : ∀ z ∈ (univ : Set M),
      (¬ Tendsto (fun t : J₀ => γ t.1) atBot (𝓝 z)) ∧
      (¬ Tendsto (fun t : J₀ => γ t.1) atTop (𝓝 z)) := fun z _ => by
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
    have : Nonempty J₀ := ⟨⟨0, GeodesicFlow.geodesicTimeDomain_zero D hreg u⟩⟩
    constructor
    · by_cases hbb : BddBelow J₀
      · intro hlim
        let a := sInf J₀
        have ha_cl : a ∈ closure J₀ := csInf_mem_closure ⟨0, GeodesicFlow.geodesicTimeDomain_zero D hreg u⟩ hbb
        have ha_not : a ∉ J₀ := fun ha => by
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 oJ₀ a ha
          linarith [csInf_le hbb (hball (by simp [abs_of_pos hδ]; linarith : a - δ / 2 ∈ Metric.ball a δ))]
        have hnhds : Tendsto γ (𝓝[J₀] a) (𝓝 z) := by
          rw [tendsto_iff_forall_eventually_mem]; intro W hW
          obtain ⟨t₁, ht₁⟩ := eventually_atBot.1 (hlim.eventually hW)
          have hlt : a < t₁.1 := lt_of_le_of_ne (csInf_le hbb t₁.2) fun heq => ha_not (heq ▸ t₁.2)
          refine Metric.mem_nhdsWithin_iff.2 ⟨t₁.1 - a, sub_pos.2 hlt, fun x ⟨hxb, hxJ⟩ => ?_⟩
          rw [Metric.mem_ball, Real.dist_eq] at hxb
          exact ht₁ ⟨x, hxJ⟩ (show x ≤ t₁.1 by linarith [(abs_lt.1 hxb).2])
        obtain ⟨K, hKcpt, hKnhds⟩ := exists_compact_mem_nhds z
        have hesc := GeodesicFlow.geodesic_causal_base_escape (T := T) D hreg met strong u
          ⟨hu.1.le, hu.2.le⟩ hnz ha_cl ha_not hKcpt
        have : (𝓝[J₀] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ha_cl
        exact (Filter.Eventually.and hesc (hnhds hKnhds)).exists.elim fun _ h => h.1 h.2
      · exact timelike_maximalGeodesic_no_limit_atBot strong compact D hreg met u hu J₀ Subset.rfl hbb z
    · by_cases hba : BddAbove J₀
      · intro hlim
        let b := sSup J₀
        have hb_cl : b ∈ closure J₀ := csSup_mem_closure ⟨0, GeodesicFlow.geodesicTimeDomain_zero D hreg u⟩ hba
        have hb_not : b ∉ J₀ := fun hb => by
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 oJ₀ b hb
          linarith [le_csSup hba (hball (by simp [abs_of_pos hδ]; linarith : b + δ / 2 ∈ Metric.ball b δ))]
        have hnhds : Tendsto γ (𝓝[J₀] b) (𝓝 z) := by
          rw [tendsto_iff_forall_eventually_mem]; intro W hW
          obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hlim.eventually hW)
          have hlt : t₁.1 < b := lt_of_le_of_ne (le_csSup hba t₁.2) fun heq => hb_not (heq ▸ t₁.2)
          refine Metric.mem_nhdsWithin_iff.2 ⟨b - t₁.1, sub_pos.2 hlt, fun x ⟨hxb, hxJ⟩ => ?_⟩
          rw [Metric.mem_ball, Real.dist_eq] at hxb
          exact ht₁ ⟨x, hxJ⟩ (show t₁.1 ≤ x by linarith [(abs_lt.1 hxb).1])
        obtain ⟨K, hKcpt, hKnhds⟩ := exists_compact_mem_nhds z
        have hesc := GeodesicFlow.geodesic_causal_base_escape (T := T) D hreg met strong u
          ⟨hu.1.le, hu.2.le⟩ hnz hb_cl hb_not hKcpt
        have : (𝓝[J₀] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hb_cl
        exact (Filter.Eventually.and hesc (hnhds hKnhds)).exists.elim fun _ h => h.1 h.2
      · exact timelike_maximalGeodesic_no_limit_atTop strong compact D hreg met u hu J₀ Subset.rfl hba z
  exact CausalCurve.no_endpoints_component oJ₀ ordJ₀ hcf oU (subset_univ _) hend ht₀ y hyU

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

end

end TruthMines.Core.Geometry.Lorentzian.MGHD
