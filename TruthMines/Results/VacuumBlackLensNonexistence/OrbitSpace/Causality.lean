module

public import TruthMines.Core.Geometry.Lorentzian.Basic
public import TruthMines.Core.Geometry.Lorentzian.CausalCone
public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.Basic
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.ChronologicalOpen
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.PushUp
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.NormalCover
public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.NonImprisonment
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global causality, proper stationary action, spacelike axial orbits, and topological censorship

Formalizes §§2.1–2.3 and §§3.1–3.3 of the smooth manifold-to-Weyl bridge `B1` for
five-dimensional stationary bi-axisymmetric vacuum black-hole exteriors:

- Domain of outer communications `DOC = I⁺(M_ext) ∩ I⁻(M_ext)` and future event horizon
  `H⁺ = ∂DOC ∩ I⁺(M_ext)`, plus the obstruction proving no stationary-invariant subset
  meeting a timelike stationary point can be achronal/acausal (§§2.1–2.3).
- Free and proper stationary `ℝ`-action (and corotating `ℝ_ξ`-action) on `DOC`,
  non-containment of `ℝ`-orbits in compact sets, and Hausdorffness of `DOC / ℝ` (§3.1).
- Spacelikeness of nonzero axial Killing orbits and positive semidefiniteness / strict
  regular-orbit positivity of the `2×2` axial Gram matrix `λ` under strong causality (§3.2).
- Path-homotopy telescope proving `π₁(E) = 1` from trivial causal homotopy relative to
  `M_ext`, together with the 5D null-geodesic index-sum negativity, longitudinal second-variation
  timelike deformation, and asymptotic radial convexity (§3.3).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Matrix
open scoped Manifold ContDiff Real unitInterval

namespace TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace

noncomputable section

open TruthMines.Core.Geometry.Lorentzian

/-! ## 1. Domain of outer communications and future horizon (§§2.1–2.3) -/

section DOC

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ, E) M} (T : TimeOrientation G)

/-- The domain of outer communications associated with an asymptotic region `M_ext`:
`DOC = I⁺(M_ext) ∩ I⁻(M_ext)`. -/
def domainOfOuterCommunications (M_ext : Set M) : Set M :=
  T.chronologicalFuture M_ext ∩ T.chronologicalPast M_ext

/-- The future event horizon bounding the domain of outer communications:
`H⁺ = ∂(DOC) ∩ I⁺(M_ext)`. -/
def futureEventHorizon (M_ext : Set M) : Set M :=
  frontier (domainOfOuterCommunications T M_ext) ∩ T.chronologicalFuture M_ext

/-- `DOC = I⁺(M_ext) ∩ I⁻(M_ext)` is an open subset of spacetime. -/
theorem isOpen_domainOfOuterCommunications (M_ext : Set M) :
    IsOpen (domainOfOuterCommunications T M_ext) :=
  (T.isOpen_chronologicalFuture M_ext).inter (T.isOpen_chronologicalPast M_ext)

/-- A subset `Σ ⊆ M` is chronologically achronal if no two points of `Σ` are
chronologically related. -/
def IsChronologicallyAchronal (S : Set M) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ¬ T.Chronological p q

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- §2.1 Obstruction: no subset invariant under a smooth flow `Ψ` can be achronal (hence
cannot be acausal) if it contains a point whose `Ψ`-orbit is smooth and future timelike
on a nondegenerate interval `[0, δ]`. -/
theorem no_stationary_invariant_achronal_slice
    (Ψ : ℝ → M → M) (S : Set M) (hAch : IsChronologicallyAchronal T S)
    (hInv : ∀ s : ℝ, MapsTo (Ψ s) S S)
    {p : M} (hp : p ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hSmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => Ψ s p))
    (hTimelike : T.IsFutureTimelikeCurveOn (Icc 0 δ) (fun s => Ψ s p))
    (hZero : Ψ 0 p = p) : False := by
  let c : SmoothCurvePiece 𝓘(ℝ, E) p (Ψ δ p) :=
    { start := 0
      finish := δ
      ordered := hδ
      curve := fun s => Ψ s p
      start_eq := hZero
      finish_eq := rfl
      smooth := fun _ _ => hSmooth.contMDiffAt }
  exact hAch p hp (Ψ δ p) (hInv δ hp) (TimeOrientation.TimelikePiece.chronological ⟨c, hTimelike⟩)

end DOC

/-! ## 2. Free and proper stationary action on the exterior (§3.1) -/

section StationaryAction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ, E) M}

/-- A continuous stationary `ℝ`-action on a time-oriented Lorentzian manifold preserving
chronology and the asymptotic end `M_ext`, where `M_ext` is chronological and has uniformly
timelike stationary translations. -/
structure StationaryAction (T : TimeOrientation G) (Ψ : ℝ → M → M) (M_ext : Set M) : Prop where
  zero : ∀ p, Ψ 0 p = p
  add : ∀ s t p, Ψ (s + t) p = Ψ s (Ψ t p)
  continuous_act : Continuous (fun x : ℝ × M => Ψ x.1 x.2)
  preserves_chronological : ∀ s p q, T.Chronological p q → T.Chronological (Ψ s p) (Ψ s q)
  ext_invariant : ∀ s, MapsTo (Ψ s) M_ext M_ext
  asymptotic_timelike : ∀ a ∈ M_ext, ∀ b ∈ M_ext, ∃ S : ℝ, ∀ s ≥ S, T.Chronological b (Ψ s a)
  ext_chronological : ∀ a ∈ M_ext, ¬ T.Chronological a a

namespace StationaryAction

variable {T : TimeOrientation G} {Ψ : ℝ → M → M} {M_ext : Set M}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem neg_cancel (h : StationaryAction T Ψ M_ext) (s : ℝ) (p : M) :
    Ψ (-s) (Ψ s p) = p := by
  rw [← h.add, neg_add_cancel, h.zero]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem doc_invariant (h : StationaryAction T Ψ M_ext) (s : ℝ) :
    MapsTo (Ψ s) (domainOfOuterCommunications T M_ext) (domainOfOuterCommunications T M_ext) := by
  rintro p ⟨⟨a, ha, hap⟩, ⟨b, hb, hpb⟩⟩
  exact ⟨⟨Ψ s a, h.ext_invariant s ha, h.preserves_chronological s a p hap⟩,
    ⟨Ψ s b, h.ext_invariant s hb, h.preserves_chronological s p b hpb⟩⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem continuous_slice (h : StationaryAction T Ψ M_ext) (s : ℝ) : Continuous (Ψ s) :=
  h.continuous_act.comp (continuous_const.prodMk continuous_id)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem int_mul_fix (h : StationaryAction T Ψ M_ext) {s : ℝ} {p : M} (hp : Ψ s p = p) :
    ∀ n : ℕ, Ψ ((n : ℝ) * s) p = p
  | 0 => by simpa using h.zero p
  | n + 1 => by
      push_cast
      rw [add_mul, one_mul, h.add, hp, int_mul_fix h hp n]

/-- Local uniform time-return bound on `DOC`: for any two exterior points `p, q ∈ DOC`,
there exist open neighborhoods `U ∈ 𝓝 p`, `V ∈ 𝓝 q` and `C ≥ 0` such that every shift
carrying a point of `U` into `V` satisfies `|s| ≤ C`. -/
theorem exists_nhds_time_bounded (h : StationaryAction T Ψ M_ext)
    {p q : M} (hp : p ∈ domainOfOuterCommunications T M_ext)
    (hq : q ∈ domainOfOuterCommunications T M_ext) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ s : ℝ, Ψ s x ∈ V → |s| ≤ C := by
  rcases hp with ⟨⟨a₁, ha₁, ha₁p⟩, ⟨b₁, hb₁, hpb₁⟩⟩
  rcases hq with ⟨⟨a₂, ha₂, ha₂q⟩, ⟨b₂, hb₂, hqb₂⟩⟩
  let U : Set M := {x | T.Chronological a₁ x} ∩ {x | T.Chronological x b₁}
  let V : Set M := {y | T.Chronological a₂ y} ∩ {y | T.Chronological y b₂}
  have hU_open : IsOpen U :=
    IsOpen.inter
      (by convert T.isOpen_chronologicalFuture {a₁} using 1; ext x; simp [TimeOrientation.chronologicalFuture])
      (by convert T.isOpen_chronologicalPast {b₁} using 1; ext x; simp [TimeOrientation.chronologicalPast])
  have hV_open : IsOpen V :=
    IsOpen.inter
      (by convert T.isOpen_chronologicalFuture {a₂} using 1; ext y; simp [TimeOrientation.chronologicalFuture])
      (by convert T.isOpen_chronologicalPast {b₂} using 1; ext y; simp [TimeOrientation.chronologicalPast])
  obtain ⟨S₁, hS₁⟩ := h.asymptotic_timelike a₁ ha₁ b₂ hb₂
  obtain ⟨S₂, hS₂⟩ := h.asymptotic_timelike a₂ ha₂ b₁ hb₁
  refine ⟨U, V, hU_open, hV_open, ⟨ha₁p, hpb₁⟩, ⟨ha₂q, hqb₂⟩, max 0 (max S₁ S₂), le_max_left _ _, ?_⟩
  intro x hx s hsx
  have hle1 : s ≤ S₁ := by
    by_contra hgt
    push Not at hgt
    have h1 : T.Chronological b₂ (Ψ s a₁) := hS₁ s hgt.le
    have h2 : T.Chronological (Ψ s a₁) (Ψ s x) := h.preserves_chronological s a₁ x hx.1
    exact h.ext_chronological b₂ hb₂ ((h1.trans h2).trans hsx.2)
  have hle2 : -s ≤ S₂ := by
    by_contra hgt
    push Not at hgt
    have h1 : T.Chronological b₁ (Ψ (-s) a₂) := hS₂ (-s) hgt.le
    have h2 : T.Chronological (Ψ (-s) a₂) (Ψ (-s) (Ψ s x)) :=
      h.preserves_chronological (-s) a₂ (Ψ s x) hsx.1
    rw [h.neg_cancel] at h2
    exact h.ext_chronological b₁ hb₁ ((h1.trans h2).trans hx.2)
  rw [abs_le]
  constructor
  · have : -max 0 (max S₁ S₂) ≤ -S₂ := neg_le_neg (le_trans (le_max_right S₁ S₂) (le_max_right 0 _))
    linarith
  · exact le_trans hle1 (le_trans (le_max_left S₁ S₂) (le_max_right 0 _))

/-- Compact-set time-return bound: for any compact `K₁, K₂ ⊆ DOC`, all times `s` mapping
a point of `K₁` into `K₂` lie in a bounded interval `[-C, C]`. -/
theorem exists_compact_time_bounded (h : StationaryAction T Ψ M_ext)
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁E : K₁ ⊆ domainOfOuterCommunications T M_ext)
    (hK₂E : K₂ ⊆ domainOfOuterCommunications T M_ext) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K₁, ∀ s : ℝ, Ψ s p ∈ K₂ → |s| ≤ C := by
  classical
  have hcov : ∀ z ∈ K₁ ×ˢ K₂, ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ z.1 ∈ U ∧ z.2 ∈ V ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ s : ℝ, Ψ s x ∈ V → |s| ≤ C := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    exact h.exists_nhds_time_bounded (hK₁E hp) (hK₂E hq)
  choose U V hUo hVo hUp hVq C hC0 hCb using hcov
  have hcomp : IsCompact (K₁ ×ˢ K₂) := hK₁.prod hK₂
  let idx := {z : M × M // z ∈ K₁ ×ˢ K₂}
  have hopen : ∀ i : idx, IsOpen (U i.1 i.2 ×ˢ V i.1 i.2) :=
    fun i => (hUo i.1 i.2).prod (hVo i.1 i.2)
  have hsub : K₁ ×ˢ K₂ ⊆ ⋃ i : idx, U i.1 i.2 ×ˢ V i.1 i.2 := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hUp z hz, hVq z hz⟩
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun i : idx => U i.1 i.2 ×ˢ V i.1 i.2) hopen hsub
  let Mbound : ℝ := F.fold max 0 (fun i => C i.1 i.2)
  have hM0 : 0 ≤ Mbound := by
    have : ∀ (S : Finset idx), 0 ≤ S.fold max 0 (fun i => C i.1 i.2) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          exact le_trans ih (le_max_right _ _)
    exact this F
  have hMle : ∀ i ∈ F, C i.1 i.2 ≤ Mbound := by
    intro i hi
    have : ∀ (S : Finset idx), i ∈ S → C i.1 i.2 ≤ S.fold max 0 (fun j => C j.1 j.2) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => cases hS
      | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          rcases Finset.mem_insert.mp hS with rfl | hmem
          · exact le_max_left _ _
          · exact le_trans (ih hmem) (le_max_right _ _)
    exact this F hi
  refine ⟨Mbound, hM0, ?_⟩
  intro p hp s hsp
  have hmem : (p, Ψ s p) ∈ ⋃ i ∈ F, U i.1 i.2 ×ˢ V i.1 i.2 := hF ⟨hp, hsp⟩
  simp only [mem_iUnion, mem_prod] at hmem
  obtain ⟨i, hiF, hpU, hspV⟩ := hmem
  exact le_trans (hCb i.1 i.2 p hpU s hspV) (hMle i hiF)

/-- The action map `(s, p) ↦ (Ψ s p, p)` on `ℝ × DOC → DOC × DOC`. -/
def docActionMap (h : StationaryAction T Ψ M_ext) :
    ℝ × domainOfOuterCommunications T M_ext →
      domainOfOuterCommunications T M_ext × domainOfOuterCommunications T M_ext :=
  fun x => (⟨Ψ x.1 x.2.1, h.doc_invariant x.1 x.2.2⟩, x.2)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem continuous_docActionMap (h : StationaryAction T Ψ M_ext) :
    Continuous h.docActionMap := by
  refine Continuous.prodMk ?_ continuous_snd
  refine Continuous.subtype_mk ?_ _
  exact h.continuous_act.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- Preimages of compact subsets under the stationary action map `(s, p) ↦ (Ψ s p, p)` on
`DOC` are compact (properness of the stationary `ℝ`-action, §3.1). -/
theorem isCompact_preimage_docActionMap [T2Space M] (h : StationaryAction T Ψ M_ext)
    {K : Set (domainOfOuterCommunications T M_ext × domainOfOuterCommunications T M_ext)}
    (hK : IsCompact K) :
    IsCompact (h.docActionMap ⁻¹' K) := by
  let K₁ : Set (domainOfOuterCommunications T M_ext) := Prod.snd '' K
  let K₂ : Set (domainOfOuterCommunications T M_ext) := Prod.fst '' K
  have hK₁ : IsCompact K₁ := hK.image continuous_snd
  have hK₂ : IsCompact K₂ := hK.image continuous_fst
  have hK₁M : IsCompact (Subtype.val '' K₁) := hK₁.image continuous_subtype_val
  have hK₂M : IsCompact (Subtype.val '' K₂) := hK₂.image continuous_subtype_val
  obtain ⟨C, _, hC⟩ := h.exists_compact_time_bounded hK₁M hK₂M
    (by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx)
    (by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx)
  have hsub : h.docActionMap ⁻¹' K ⊆ Icc (-C) C ×ˢ K₁ := by
    rintro ⟨s, p⟩ hsp
    have hp1 : p ∈ K₁ := ⟨h.docActionMap (s, p), hsp, rfl⟩
    have hp2 : (⟨Ψ s p.1, h.doc_invariant s p.2⟩ : domainOfOuterCommunications T M_ext) ∈ K₂ :=
      ⟨h.docActionMap (s, p), hsp, rfl⟩
    have hs : |s| ≤ C := hC p.1 ⟨p, hp1, rfl⟩ s ⟨⟨Ψ s p.1, h.doc_invariant s p.2⟩, hp2, rfl⟩
    exact ⟨abs_le.mp hs, hp1⟩
  have hbox : IsCompact (Icc (-C) C ×ˢ K₁) := isCompact_Icc.prod hK₁
  have hclosed : IsClosed (h.docActionMap ⁻¹' K) :=
    hK.isClosed.preimage h.continuous_docActionMap
  exact hbox.of_isClosed_subset hclosed hsub

/-- Properness (`IsProperMap`) of the stationary `ℝ`-action on `DOC` (§3.1). -/
theorem isProperMap_docActionMap [T2Space M] [LocallyCompactSpace M]
    (h : StationaryAction T Ψ M_ext) :
    IsProperMap h.docActionMap := by
  have : LocallyCompactSpace (domainOfOuterCommunications T M_ext) :=
    (isOpen_domainOfOuterCommunications T M_ext).locallyCompactSpace
  exact isProperMap_iff_isCompact_preimage.mpr ⟨h.continuous_docActionMap, fun _ hK =>
    h.isCompact_preimage_docActionMap hK⟩

/-- Freeness of the stationary `ℝ`-action on `DOC`: all stabilizers are trivial (§3.1). -/
theorem free (h : StationaryAction T Ψ M_ext)
    {p : M} (hp : p ∈ domainOfOuterCommunications T M_ext) {s : ℝ} (hfix : Ψ s p = p) :
    s = 0 := by
  by_contra hs
  obtain ⟨U, V, _, _, hpU, hpV, C, _, hC⟩ := h.exists_nhds_time_bounded hp hp
  have hspos : 0 < |s| := abs_pos.mpr hs
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |s|)
  have hbound : |(n : ℝ) * s| ≤ C := hC p hpU ((n : ℝ) * s) (by rwa [h.int_mul_fix hfix n])
  rw [abs_mul, Nat.abs_cast] at hbound
  have hgt : C < (n : ℝ) * |s| := (div_lt_iff₀ hspos).mp hn
  linarith

/-- No stationary `ℝ`-orbit in `DOC` is contained in a compact subset of `DOC` (§3.1).
In particular, `T` cannot lie in the span of the axial Killing fields at any point of `DOC`. -/
theorem orbit_not_subset_compact (h : StationaryAction T Ψ M_ext)
    {p : M} (hp : p ∈ domainOfOuterCommunications T M_ext)
    {K : Set M} (hK : IsCompact K) (hKE : K ⊆ domainOfOuterCommunications T M_ext)
    (horb : ∀ s : ℝ, Ψ s p ∈ K) : False := by
  obtain ⟨C, _, hC⟩ := h.exists_compact_time_bounded isCompact_singleton hK
    (singleton_subset_iff.mpr hp) hKE
  have h1 : |C + 1| ≤ C := hC p (mem_singleton p) (C + 1) (horb (C + 1))
  have h2 : C + 1 ≤ |C + 1| := le_abs_self (C + 1)
  linarith

/-- Compact-group-twisted (corotating) flow `Ψ_ξ(s, p) = Φ(Ω s, Ψ s p)` inherits compact
time-return bounds, properness, and freeness on `DOC` (§3.1). -/
theorem corotating_time_bounded {G_grp : Type*} [TopologicalSpace G_grp] [CompactSpace G_grp]
    [Group G_grp] [IsTopologicalGroup G_grp]
    (h : StationaryAction T Ψ M_ext)
    (Φ : G_grp → M → M) (hΦ_cont : Continuous (fun x : G_grp × M => Φ x.1 x.2))
    (hΦ_inv : ∀ g : G_grp, MapsTo (Φ g) (domainOfOuterCommunications T M_ext)
      (domainOfOuterCommunications T M_ext))
    (hΦ_mul : ∀ g₁ g₂ p, Φ (g₁ * g₂) p = Φ g₁ (Φ g₂ p))
    (hΦ_one : ∀ p, Φ 1 p = p)
    (Ω : ℝ → G_grp)
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁E : K₁ ⊆ domainOfOuterCommunications T M_ext)
    (hK₂E : K₂ ⊆ domainOfOuterCommunications T M_ext) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K₁, ∀ s : ℝ, Φ (Ω s) (Ψ s p) ∈ K₂ → |s| ≤ C := by
  let K₂' : Set M := (fun x : G_grp × M => Φ x.1 x.2) '' (univ ×ˢ K₂)
  have hK₂' : IsCompact K₂' := (isCompact_univ.prod hK₂).image hΦ_cont
  have hK₂'E : K₂' ⊆ domainOfOuterCommunications T M_ext := by
    rintro _ ⟨⟨g, q⟩, ⟨_, hq⟩, rfl⟩
    exact hΦ_inv g (hK₂E hq)
  obtain ⟨C, hC0, hC⟩ := h.exists_compact_time_bounded hK₁ hK₂' hK₁E hK₂'E
  refine ⟨C, hC0, fun p hp s hsp => hC p hp s ?_⟩
  refine ⟨((Ω s)⁻¹, Φ (Ω s) (Ψ s p)), ⟨mem_univ _, hsp⟩, ?_⟩
  dsimp only
  rw [← hΦ_mul, inv_mul_cancel, hΦ_one]

theorem corotating_free {G_grp : Type*} [TopologicalSpace G_grp] [CompactSpace G_grp]
    [Group G_grp] [IsTopologicalGroup G_grp]
    (h : StationaryAction T Ψ M_ext)
    (Φ : G_grp → M → M) (hΦ_cont : Continuous (fun x : G_grp × M => Φ x.1 x.2))
    (hΦ_inv : ∀ g : G_grp, MapsTo (Φ g) (domainOfOuterCommunications T M_ext)
      (domainOfOuterCommunications T M_ext))
    (hΦ_mul : ∀ g₁ g₂ p, Φ (g₁ * g₂) p = Φ g₁ (Φ g₂ p))
    (hΦ_one : ∀ p, Φ 1 p = p)
    (hComm : ∀ g s p, Φ g (Ψ s p) = Ψ s (Φ g p))
    (Ω : ℝ → G_grp) (hΩ_zero : Ω 0 = 1) (hΩ_add : ∀ s t, Ω (s + t) = Ω s * Ω t)
    {p : M} (hp : p ∈ domainOfOuterCommunications T M_ext)
    {s : ℝ} (hfix : Φ (Ω s) (Ψ s p) = p) : s = 0 := by
  by_contra hs
  obtain ⟨C, _, hC⟩ := h.corotating_time_bounded Φ hΦ_cont hΦ_inv hΦ_mul hΦ_one Ω
    isCompact_singleton isCompact_singleton
    (singleton_subset_iff.mpr hp) (singleton_subset_iff.mpr hp)
  have hiter : ∀ n : ℕ, Φ (Ω ((n : ℝ) * s)) (Ψ ((n : ℝ) * s) p) = p := by
    intro n
    induction n with
    | zero => simp [hΩ_zero, h.zero, hΦ_one]
    | succ n ih =>
        push_cast
        rw [add_mul, one_mul, hΩ_add, h.add, hΦ_mul, hComm (Ω s), hfix, ih]
  have hspos : 0 < |s| := abs_pos.mpr hs
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |s|)
  have hbound : |(n : ℝ) * s| ≤ C := hC p (mem_singleton p) ((n : ℝ) * s) (by rw [hiter n]; rfl)
  rw [abs_mul, Nat.abs_cast] at hbound
  have hgt : C < (n : ℝ) * |s| := (div_lt_iff₀ hspos).mp hn
  linarith

/-- The `ℝ`-orbit equivalence relation on `DOC`. -/
def orbitSetoid (h : StationaryAction T Ψ M_ext) : Setoid (domainOfOuterCommunications T M_ext) where
  r p q := ∃ s : ℝ, Ψ s p.1 = q.1
  iseqv :=
    { refl := fun p => ⟨0, h.zero p.1⟩
      symm := fun ⟨s, hs⟩ => ⟨-s, by rw [← hs, h.neg_cancel]⟩
      trans := fun ⟨s, hs⟩ ⟨t, ht⟩ => ⟨t + s, by rw [h.add, hs, ht]⟩ }

/-- The orbit relation is closed in `DOC × DOC`, giving Hausdorffness of the stationary
quotient `DOC / ℝ` (§3.1). -/
theorem isClosed_orbitRel [T2Space M] (h : StationaryAction T Ψ M_ext) :
    IsClosed {z : domainOfOuterCommunications T M_ext × domainOfOuterCommunications T M_ext |
      (h.orbitSetoid).r z.1 z.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨p, q⟩ hnot
  obtain ⟨U, V, hUo, hVo, hpU, hqV, C, _, hC⟩ := h.exists_nhds_time_bounded p.2 q.2
  have hsep : ∀ s ∈ Icc (-C) C, ∃ (W : Set ℝ) (Us Vs : Set M), IsOpen W ∧ IsOpen Us ∧ IsOpen Vs ∧
      s ∈ W ∧ p.1 ∈ Us ∧ q.1 ∈ Vs ∧ ∀ t ∈ W, ∀ x ∈ Us, Ψ t x ∉ Vs := by
    intro s _
    have hne : Ψ s p.1 ≠ q.1 := fun heq => hnot ⟨s, heq⟩
    obtain ⟨A, B, hAo, hBo, hA, hB, hAB⟩ := t2_separation hne
    have hpre : (s, p.1) ∈ (fun z : ℝ × M => Ψ z.1 z.2) ⁻¹' A := hA
    have hopen_pre : IsOpen ((fun z : ℝ × M => Ψ z.1 z.2) ⁻¹' A) := hAo.preimage h.continuous_act
    obtain ⟨W, Us, hWo, hUso, hsW, hpUs, hsub⟩ := isOpen_prod_iff.mp hopen_pre s p.1 hpre
    refine ⟨W, Us, B, hWo, hUso, hBo, hsW, hpUs, hB, fun t ht x hx hB' => ?_⟩
    exact Set.disjoint_left.mp hAB (show Ψ t x ∈ A from hsub (show (t, x) ∈ W ×ˢ Us from ⟨ht, hx⟩)) hB'
  choose W Us Vs hWo hUso hVso hsW hpUs hqVs hdisj using hsep
  let idx := {s : ℝ // s ∈ Icc (-C) C}
  have hcov : Icc (-C) C ⊆ ⋃ i : idx, W i.1 i.2 := fun s hs =>
    mem_iUnion.mpr ⟨⟨s, hs⟩, hsW s hs⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun i : idx => W i.1 i.2)
    (fun i => hWo i.1 i.2) hcov
  let U' : Set M := U ∩ ⋂ i ∈ F, Us i.1 i.2
  let V' : Set M := V ∩ ⋂ i ∈ F, Vs i.1 i.2
  have hU'o : IsOpen U' := hUo.inter (isOpen_biInter_finset fun i _ => hUso i.1 i.2)
  have hV'o : IsOpen V' := hVo.inter (isOpen_biInter_finset fun i _ => hVso i.1 i.2)
  have hpU' : p.1 ∈ U' := ⟨hpU, mem_iInter₂.mpr fun i _ => hpUs i.1 i.2⟩
  have hqV' : q.1 ∈ V' := ⟨hqV, mem_iInter₂.mpr fun i _ => hqVs i.1 i.2⟩
  refine Filter.mem_of_superset ((hU'o.preimage continuous_subtype_val).prod
    (hV'o.preimage continuous_subtype_val) |>.mem_nhds ⟨hpU', hqV'⟩) ?_
  rintro ⟨x, y⟩ ⟨hxU', hyV'⟩ ⟨s, hs⟩
  have hsIcc : s ∈ Icc (-C) C := abs_le.mp (hC x.1 hxU'.1 s (hs.symm ▸ hyV'.1))
  have hsW' : s ∈ ⋃ i ∈ F, W i.1 i.2 := hF hsIcc
  simp only [mem_iUnion] at hsW'
  obtain ⟨i, hiF, hsi⟩ := hsW'
  exact hdisj i.1 i.2 s hsi x.1 (mem_iInter₂.mp hxU'.2 i hiF)
    (hs.symm ▸ mem_iInter₂.mp hyV'.2 i hiF)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The quotient map `DOC → DOC / ℝ` is an open map. -/
theorem isOpenMap_orbitQuotient (h : StationaryAction T Ψ M_ext) :
    IsOpenMap (Quotient.mk h.orbitSetoid) := by
  intro U hU
  rw [isOpen_coinduced]
  have heq : (Quotient.mk h.orbitSetoid) ⁻¹' ((Quotient.mk h.orbitSetoid) '' U) =
      ⋃ s : ℝ, (fun p : domainOfOuterCommunications T M_ext =>
        (⟨Ψ (-s) p.1, h.doc_invariant (-s) p.2⟩ : domainOfOuterCommunications T M_ext)) ⁻¹' U := by
    ext p
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨q, hqU, hqp⟩
      obtain ⟨s, hs⟩ := Quotient.exact hqp
      refine ⟨s, ?_⟩
      have hsub : (⟨Ψ (-s) p.1, h.doc_invariant (-s) p.2⟩ : domainOfOuterCommunications T M_ext) = q := by
        apply Subtype.ext
        change Ψ (-s) p.1 = q.1
        rw [← hs, h.neg_cancel]
      rwa [hsub]
    · rintro ⟨s, hsU⟩
      refine ⟨⟨Ψ (-s) p.1, h.doc_invariant (-s) p.2⟩, hsU, Quotient.sound ⟨s, ?_⟩⟩
      change Ψ s (Ψ (-s) p.1) = p.1
      rw [← h.add, add_neg_cancel, h.zero]
  change IsOpen ((Quotient.mk h.orbitSetoid) ⁻¹' ((Quotient.mk h.orbitSetoid) '' U))
  rw [heq]
  refine isOpen_iUnion fun s => hU.preimage ?_
  exact Continuous.subtype_mk ((h.continuous_slice (-s)).comp continuous_subtype_val) _

/-- The stationary orbit space `DOC / ℝ` is Hausdorff (`T2Space`, §3.1). -/
theorem t2Space_orbitQuotient [T2Space M] (h : StationaryAction T Ψ M_ext) :
    T2Space (Quotient h.orbitSetoid) := by
  constructor
  intro x y hxy
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  obtain ⟨q, rfl⟩ := Quotient.exists_rep y
  have hnot : (p, q) ∉ {z : domainOfOuterCommunications T M_ext ×
      domainOfOuterCommunications T M_ext | h.orbitSetoid.r z.1 z.2} :=
    fun hr => hxy (Quotient.sound hr)
  have hopen := h.isClosed_orbitRel.isOpen_compl
  obtain ⟨U, V, hUo, hVo, hpU, hqV, hsub⟩ := isOpen_prod_iff.mp hopen p q hnot
  refine ⟨Quotient.mk h.orbitSetoid '' U, Quotient.mk h.orbitSetoid '' V,
    h.isOpenMap_orbitQuotient U hUo, h.isOpenMap_orbitQuotient V hVo,
    ⟨p, hpU, rfl⟩, ⟨q, hqV, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, haU, rfl⟩ ⟨b, hbV, hab⟩
  have hrel : (a, b) ∈ {z : domainOfOuterCommunications T M_ext ×
      domainOfOuterCommunications T M_ext | h.orbitSetoid.r z.1 z.2} :=
    Quotient.exact hab.symm
  exact hsub ⟨haU, hbV⟩ hrel

end StationaryAction

end StationaryAction

/-! ## 3. Spacelike axial orbits (§3.2) -/

section SpacelikeAxial

/-- Finite pigeonhole recurrence in any compact additive topological group: for every element
`a` and every neighborhood `W ∈ 𝓝 0`, there is a positive integer multiple `k • a ∈ W`. -/
theorem compactAddGroup_pigeonhole_return {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [AddCommGroup A] [IsTopologicalAddGroup A]
    (a : A) {W : Set A} (hW : W ∈ 𝓝 (0 : A)) :
    ∃ k : ℕ, 0 < k ∧ k • a ∈ W := by
  have hcont : ContinuousAt (fun p : A × A => p.1 - p.2) (0, 0) :=
    (continuous_fst.sub continuous_snd).continuousAt
  have hpre : (fun p : A × A => p.1 - p.2) ⁻¹' W ∈ 𝓝 ((0 : A), (0 : A)) := by
    apply hcont.preimage_mem_nhds
    simpa using hW
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := hpre
  obtain ⟨U, hUsub', hUo, h0U⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
  have hdiff : ∀ x ∈ U, ∀ y ∈ U, x - y ∈ W := fun x hx y hy =>
    hUsub (show (x, y) ∈ U₁ ×ˢ U₂ from ⟨(hUsub' hx).1, (hUsub' hy).2⟩)
  have hcov : (univ : Set A) ⊆ ⋃ x : A, (fun y => x + y) '' U := by
    intro y _
    exact mem_iUnion.mpr ⟨y, 0, h0U, add_zero y⟩
  have hopen : ∀ x : A, IsOpen ((fun y => x + y) '' U) := fun x =>
    (Homeomorph.addLeft x).isOpenMap U hUo
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : A => (fun y => x + y) '' U) hopen hcov
  have hchoose : ∀ n : Fin (F.card + 1), ∃ x ∈ F, (n.1 • a) ∈ (fun y => x + y) '' U := by
    intro n
    obtain ⟨x, hxF, hmem⟩ := mem_iUnion₂.mp (hF (mem_univ (n.1 • a)))
    exact ⟨x, hxF, hmem⟩
  choose c hcF hcmem using hchoose
  have hlt : Fintype.card {x : A // x ∈ F} < Fintype.card (Fin (F.card + 1)) := by
    simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n : Fin (F.card + 1) => (⟨c n, hcF n⟩ : {x : A // x ∈ F})) hlt
  have hceq : c i = c j := congrArg Subtype.val heq
  obtain ⟨ui, huiU, hui⟩ := hcmem i
  obtain ⟨uj, hujU, huj⟩ := hcmem j
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · refine ⟨j.1 - i.1, Nat.sub_pos_of_lt hlt', ?_⟩
    have hsub_eq : (j.1 - i.1) • a = uj - ui := by
      have h1 : (j.1 - i.1) • a + i.1 • a = j.1 • a := by
        rw [← add_nsmul, Nat.sub_add_cancel hlt'.le]
      rw [← hui, ← huj, hceq] at h1
      have h2 : (j.1 - i.1) • a = (c j + uj) - (c j + ui) := eq_sub_of_add_eq h1
      simpa [add_sub_add_left_eq_sub] using h2
    rw [hsub_eq]
    exact hdiff uj hujU ui huiU
  · refine ⟨i.1 - j.1, Nat.sub_pos_of_lt hgt', ?_⟩
    have hsub_eq : (i.1 - j.1) • a = ui - uj := by
      have h1 : (i.1 - j.1) • a + j.1 • a = i.1 • a := by
        rw [← add_nsmul, Nat.sub_add_cancel hgt'.le]
      rw [← hui, ← huj, hceq] at h1
      have h2 : (i.1 - j.1) • a = (c j + ui) - (c j + uj) := eq_sub_of_add_eq h1
      simpa [add_sub_add_left_eq_sub] using h2
    rw [hsub_eq]
    exact hdiff ui huiU uj hujU

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- §3.2 Spacelike axial orbits: in a strongly causal spacetime, any smooth nonconstant
one-parameter orbit inside a compact abelian isometry group action (with constant metric
squared speed and everywhere nonzero velocity) must be strictly spacelike (`g(v, v) > 0`). -/
theorem axial_orbit_spacelike
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
    (hStrong : T.StronglyCausal)
    (Φ : A → M → M)
    (hΦ_zero : ∀ q, Φ 0 q = q)
    (hΦ_add : ∀ a b q, Φ (a + b) q = Φ a (Φ b q))
    {p : M} (hΦ_cont : Continuous (fun a : A => Φ a p))
    (hom : ℝ → A) (hhom_zero : hom 0 = 0) (hhom_add : ∀ s t, hom (s + t) = hom s + hom t)
    (hSmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => Φ (hom s) p))
    (hVelNe : ∀ s : ℝ, (@curveVelocity E E M _ _ _ 𝓘(ℝ, E) _ _ (fun t => Φ (hom t) p) s) ≠ 0)
    (hConstSpeed : ∀ s : ℝ,
      G.form (Φ (hom s) p) (@curveVelocity E E M _ _ _ 𝓘(ℝ, E) _ _ (fun t => Φ (hom t) p) s)
        (@curveVelocity E E M _ _ _ 𝓘(ℝ, E) _ _ (fun t => Φ (hom t) p) s) =
      G.form (Φ (hom 0) p) (@curveVelocity E E M _ _ _ 𝓘(ℝ, E) _ _ (fun t => Φ (hom t) p) 0)
        (@curveVelocity E E M _ _ _ 𝓘(ℝ, E) _ _ (fun t => Φ (hom t) p) 0))
    (hOrientCont : Continuous (fun s =>
      G.form (Φ (hom s) p) (T.field (Φ (hom s) p))
        (@curveVelocity E E M _ _ _ 𝓘(ℝ, E) _ _ (fun t => Φ (hom t) p) s)))
    (hNonconst : ∃ t₁ : ℝ, 0 < t₁ ∧ Φ (hom t₁) p ≠ p) :
    0 < G.form (Φ (hom 0) p) (@curveVelocity E E M _ _ _ 𝓘(ℝ, E) _ _ (fun t => Φ (hom t) p) 0)
      (@curveVelocity E E M _ _ _ 𝓘(ℝ, E) _ _ (fun t => Φ (hom t) p) 0) := by
  by_contra hle
  push Not at hle
  let γ : ℝ → M := fun s => Φ (hom s) p
  have hγ0 : γ 0 = p := by simp [γ, hhom_zero, hΦ_zero]
  have hhom_neg : ∀ s : ℝ, hom (-s) = -(hom s) := fun s => by
    apply eq_neg_of_add_eq_zero_left
    rw [← hhom_add, neg_add_cancel, hhom_zero]
  have hsq : ∀ s : ℝ, G.form (γ s) (curveVelocity γ s)
      (curveVelocity γ s) ≤ 0 := fun s => (hConstSpeed s).trans_le hle
  have hpair_ne : ∀ s : ℝ,
      G.form (γ s) (T.field (γ s)) (curveVelocity γ s) ≠ 0 := by
    intro s hzero
    have hpos := ObserverFrame.positive_perpendicular G (T.timelike (γ s)) (hVelNe s) hzero
    linarith [hsq s]
  have hsign : (∀ s : ℝ, G.form (γ s) (T.field (γ s)) (curveVelocity γ s) < 0) ∨
      (∀ s : ℝ, 0 < G.form (γ s) (T.field (γ s)) (curveVelocity γ s)) := by
    rcases lt_or_gt_of_ne (hpair_ne 0) with hneg | hpos
    · left
      intro s
      by_contra hs
      push Not at hs
      have hpos' : 0 < G.form (γ s) (T.field (γ s)) (curveVelocity γ s) :=
        lt_of_le_of_ne hs (Ne.symm (hpair_ne s))
      have h0mem : (0 : ℝ) ∈ Set.Icc (G.form (γ 0) (T.field (γ 0)) (curveVelocity γ 0))
          (G.form (γ s) (T.field (γ s)) (curveVelocity γ s)) := ⟨hneg.le, hpos'.le⟩
      obtain ⟨t₀, _, ht₀⟩ := intermediate_value_uIcc hOrientCont.continuousOn
        (Set.Icc_subset_uIcc h0mem)
      exact hpair_ne t₀ ht₀
    · right
      intro s
      by_contra hs
      push Not at hs
      have hneg' : G.form (γ s) (T.field (γ s)) (curveVelocity γ s) < 0 :=
        lt_of_le_of_ne hs (hpair_ne s)
      have h0mem : (0 : ℝ) ∈ Set.Icc (G.form (γ s) (T.field (γ s)) (curveVelocity γ s))
          (G.form (γ 0) (T.field (γ 0)) (curveVelocity γ 0)) := ⟨hneg'.le, hpos.le⟩
      obtain ⟨t₀, _, ht₀⟩ := intermediate_value_uIcc hOrientCont.continuousOn
        (Set.Icc_subset_uIcc' h0mem)
      exact hpair_ne t₀ ht₀
  have hexists_future : ∃ (η : ℝ → A) (t₁ : ℝ), 0 < t₁ ∧ η 0 = 0 ∧
      (∀ s t, η (s + t) = η s + η t) ∧ Φ (η t₁) p ≠ p ∧
      (∀ a b : ℝ, a ≤ b → T.Causal (Φ (η a) p) (Φ (η b) p)) := by
    rcases hsign with hfut | hpast
    · obtain ⟨t₁, ht₁, hne⟩ := hNonconst
      refine ⟨hom, t₁, ht₁, hhom_zero, hhom_add, hne, fun a b hab => ?_⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Relation.ReflTransGen.refl
      · let c : SmoothCurvePiece 𝓘(ℝ, E) (γ a) (γ b) :=
          { start := a
            finish := b
            ordered := hlt
            curve := γ
            start_eq := rfl
            finish_eq := rfl
            smooth := fun _ _ => hSmooth.contMDiffAt }
        exact Relation.ReflTransGen.single ⟨c, fun t _ => ⟨⟨hsq t, (hfut t).le⟩, hVelNe t⟩⟩
    · obtain ⟨t₁, ht₁, hne⟩ := hNonconst
      let η : ℝ → A := fun s => hom (-s)
      have hη0 : η 0 = 0 := by simp [η, hhom_zero]
      have hηadd : ∀ s t, η (s + t) = η s + η t := fun s t => by
        simp only [η]
        rw [neg_add, hhom_add]
      have hne' : Φ (η t₁) p ≠ p := by
        intro heq
        apply hne
        calc Φ (hom t₁) p = Φ (hom t₁) (Φ (hom (-t₁)) p) := by rw [heq]
          _ = Φ (hom t₁ + hom (-t₁)) p := by rw [← hΦ_add]
          _ = Φ 0 p := by rw [hhom_neg, add_neg_cancel]
          _ = p := hΦ_zero p
      have hneg_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => γ (-t)) :=
        hSmooth.comp contDiff_neg.contMDiff
      have hneg_vel : ∀ s : ℝ,
          @curveVelocity E E M _ _ _ 𝓘(ℝ, E) _ _ (fun t => γ (-t)) s =
            -(@curveVelocity E E M _ _ _ 𝓘(ℝ, E) _ _ γ (-s)) := by
        intro s
        unfold curveVelocity
        have hcomp := mfderiv_comp s
          (hSmooth.contMDiffAt (x := -s) |>.mdifferentiableAt (by simp))
          ((contDiff_neg (n := ∞)).contMDiff.contMDiffAt (x := s) |>.mdifferentiableAt (by simp))
        have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ Neg.neg) s (1 : ℝ) =
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (-s)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Neg.neg s (1 : ℝ)) :=
          DFunLike.congr_fun hcomp (1 : ℝ)
        have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Neg.neg s (1 : ℝ) = (-1 : ℝ) := by
          have hfd : fderiv ℝ Neg.neg s = -ContinuousLinearMap.id ℝ ℝ :=
            (hasFDerivAt_id (𝕜 := ℝ) s).neg.fderiv
          rw [mfderiv_eq_fderiv, hfd]
          rfl
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ Neg.neg) s (1 : ℝ) = _
        rw [h1, h2]
        simp
      refine ⟨η, t₁, ht₁, hη0, hηadd, hne', fun a b hab => ?_⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Relation.ReflTransGen.refl
      · let c : SmoothCurvePiece 𝓘(ℝ, E) (γ (-a)) (γ (-b)) :=
          { start := a
            finish := b
            ordered := hlt
            curve := fun t => γ (-t)
            start_eq := rfl
            finish_eq := rfl
            smooth := fun _ _ => hneg_smooth.contMDiffAt }
        refine Relation.ReflTransGen.single ⟨c, fun t _ => ?_⟩
        rw [hneg_vel t]
        refine ⟨⟨?_, ?_⟩, neg_ne_zero.mpr (hVelNe (-t))⟩
        · simpa using hsq (-t)
        · have hpos := hpast (-t)
          simpa using (neg_nonpos.mpr hpos.le)
  obtain ⟨η, t₁, ht₁, hη0, hηadd, hne, hCausal⟩ := hexists_future
  obtain ⟨W, _, hWo, _, hpW, hnt₁W, hdisj⟩ := t2_separation hne.symm
  have ht₁notW : Φ (η t₁) p ∉ W := fun h => Set.disjoint_left.mp hdisj h hnt₁W
  obtain ⟨V, hVo, hpV, _, hcap⟩ := hStrong p W hWo hpW
  have hpreV : (fun a : A => Φ a p) ⁻¹' V ∈ 𝓝 (0 : A) := by
    apply hΦ_cont.continuousAt.preimage_mem_nhds
    simpa [hΦ_zero p] using hVo.mem_nhds hpV
  obtain ⟨k, hkpos, hka⟩ := compactAddGroup_pigeonhole_return (η t₁) hpreV
  have hηmul : ∀ n : ℕ, η ((n : ℝ) * t₁) = n • η t₁ := by
    intro n
    induction n with
    | zero => simp [hη0]
    | succ n ih =>
        push_cast
        rw [add_mul, one_mul, hηadd, ih, add_nsmul, one_nsmul]
  have hkt₁V : Φ (η ((k : ℝ) * t₁)) p ∈ V := by
    rw [hηmul k]
    exact hka
  have hkge : t₁ ≤ (k : ℝ) * t₁ := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
    nlinarith
  have h0inV : Φ (η 0) p ∈ V := by simpa [hη0, hΦ_zero p] using hpV
  have hmid : Φ (η t₁) p ∈ W :=
    GeodesicExponential.captured_between hcap h0inV hkt₁V
      (hCausal 0 t₁ ht₁.le) (hCausal t₁ ((k : ℝ) * t₁) hkge)
  exact ht₁notW hmid

/-- A symmetric `2×2` axial Gram matrix `lam` whose quadratic form is strictly positive on
every nonzero axial combination is positive semidefinite everywhere, and has strictly positive
determinant `0 < lam.det` whenever the two axial generators are linearly independent (§3.2). -/
theorem axial_gram_posSemidef_and_det_pos
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Φ₁ Φ₂ : V) (lam : Matrix (Fin 2) (Fin 2) ℝ) (hSymm : lam.IsSymm)
    (hPos : ∀ c : Fin 2 → ℝ, c 0 • Φ₁ + c 1 • Φ₂ ≠ 0 → 0 < c ⬝ᵥ lam *ᵥ c)
    (hZero : ∀ c : Fin 2 → ℝ, c 0 • Φ₁ + c 1 • Φ₂ = 0 → c ⬝ᵥ lam *ᵥ c = 0) :
    (∀ c : Fin 2 → ℝ, 0 ≤ c ⬝ᵥ lam *ᵥ c) ∧
      (LinearIndependent ℝ ![Φ₁, Φ₂] → 0 < lam.det) := by
  have hnonneg : ∀ c : Fin 2 → ℝ, 0 ≤ c ⬝ᵥ lam *ᵥ c := by
    intro c
    by_cases h0 : c 0 • Φ₁ + c 1 • Φ₂ = 0
    · rw [hZero c h0]
    · exact (hPos c h0).le
  refine ⟨hnonneg, ?_⟩
  intro hLI
  have hstrict : ∀ c : Fin 2 → ℝ, c ≠ 0 → 0 < c ⬝ᵥ lam *ᵥ c := by
    intro c hc
    apply hPos c
    intro hcomb
    have hsum : ∑ i : Fin 2, c i • (![Φ₁, Φ₂] i) = 0 := by
      simpa [Fin.sum_univ_two] using hcomb
    have hcz : ∀ i : Fin 2, c i = 0 := (Fintype.linearIndependent_iff.mp hLI) c hsum
    exact hc (funext hcz)
  have h00 : 0 < lam 0 0 := by
    have := hstrict ![1, 0] (by intro h; have := congrFun h 0; norm_num at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
  have h01 : lam 1 0 = lam 0 1 := by
    have := congrFun (congrFun hSymm 0) 1
    simpa [Matrix.transpose_apply] using this
  have hdet_eq : lam.det = lam 0 0 * lam 1 1 - lam 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, h01]; ring
  let c : Fin 2 → ℝ := ![-lam 0 1, lam 0 0]
  have hcne : c ≠ 0 := by
    intro h
    have := congrFun h 1
    simp [c] at this
    linarith
  have hqc : 0 < c ⬝ᵥ lam *ᵥ c := hstrict c hcne
  have hqc_eq : c ⬝ᵥ lam *ᵥ c = lam 0 0 * (lam 0 0 * lam 1 1 - lam 0 1 ^ 2) := by
    simp only [c, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h01]
    ring
  rw [hqc_eq] at hqc
  rw [hdet_eq]
  nlinarith

end SpacelikeAxial

/-! ## 4. Simple connectedness / topological censorship (§3.3) -/

section TopologicalCensorship

/-- Convex linear homotopy between two paths in the unit interval `I = [0, 1]` with the
same endpoints. -/
private theorem unitInterval_path_homotopic {a b : I} (p q : Path a b) : p.Homotopic q := by
  refine ⟨{
    toFun := fun z =>
      ⟨(1 - (z.1 : ℝ)) * (p z.2 : ℝ) + (z.1 : ℝ) * (q z.2 : ℝ),
        by
          have hs0 : 0 ≤ (z.1 : ℝ) := z.1.2.1
          have hs1 : (z.1 : ℝ) ≤ 1 := z.1.2.2
          have hp0 : 0 ≤ (p z.2 : ℝ) := (p z.2).2.1
          have hq0 : 0 ≤ (q z.2 : ℝ) := (q z.2).2.1
          nlinarith,
        by
          have hs0 : 0 ≤ (z.1 : ℝ) := z.1.2.1
          have hs1 : (z.1 : ℝ) ≤ 1 := z.1.2.2
          have hp1 : (p z.2 : ℝ) ≤ 1 := (p z.2).2.2
          have hq1 : (q z.2 : ℝ) ≤ 1 := (q z.2).2.2
          nlinarith⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (p.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (q.continuous.comp continuous_snd)))
    map_zero_left := fun t => by ext; simp
    map_one_left := fun t => by ext; simp
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · ext; simp [p.source, q.source]; ring
      · ext; simp [p.target, q.target]; ring }⟩

/-- §3.3 Topological censorship path-homotopy telescope:
Let `X` be a topological space, `M_ext ⊆ X` an asymptotic region whose loops are
null-homotopic in `X`, and `IsCausal` a concatenation-closed predicate on paths in `X`.
Suppose every point `p ∈ X` admits an open neighborhood `U_p` with `a_p, b_p ∈ M_ext` and
causal paths `c_p : Path a_p p`, `d_p : Path p b_p` such that every point `q ∈ U_p` connects
to `p` by a path `τ_q` in `U_p` with `c_p.trans τ_q` homotopic to a causal path and
`τ_q.symm.trans d_p` homotopic to a causal path, and any path inside `U_p` between `y, z ∈ U_p`
is homotopic to `τ_y.symm.trans τ_z`.
If every causal path with both endpoints in `M_ext` is homotopic rel endpoints to a path
staying inside `M_ext`, then `π₁(X, x₀)` is trivial (`Subsingleton (FundamentalGroup X x₀)`). -/
theorem fundamentalGroup_subsingleton_of_causal_homotopy
    {X : Type*} [TopologicalSpace X]
    (M_ext : Set X)
    (hExtSimplyConn : ∀ x₀ ∈ M_ext, ∀ μ : Path x₀ x₀, (∀ t, μ t ∈ M_ext) →
      μ.Homotopic (Path.refl x₀))
    (IsCausal : ∀ {a b : X}, Path a b → Prop)
    (hCausal_trans : ∀ {a b c : X} {p : Path a b} {q : Path b c},
      IsCausal p → IsCausal q → IsCausal (p.trans q))
    (hLocal : ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∃ (a b : X), a ∈ M_ext ∧ b ∈ M_ext ∧
      ∃ (cp : Path a p) (dp : Path p b), IsCausal cp ∧ IsCausal dp ∧
      ∃ (τ : ∀ q ∈ U, Path p q),
        (∀ (q : X) (hq : q ∈ U), ∃ c' : Path a q, IsCausal c' ∧ (cp.trans (τ q hq)).Homotopic c') ∧
        (∀ (q : X) (hq : q ∈ U), ∃ d' : Path q b, IsCausal d' ∧ ((τ q hq).symm.trans dp).Homotopic d') ∧
        (∀ {y z : X} (hy : y ∈ U) (hz : z ∈ U) (segP : Path y z),
          (∀ t, segP t ∈ U) → segP.Homotopic ((τ y hy).symm.trans (τ z hz))))
    (hCausalTriv : ∀ {a b : X}, a ∈ M_ext → b ∈ M_ext → ∀ γ : Path a b, IsCausal γ →
      ∃ μ : Path a b, (∀ t, μ t ∈ M_ext) ∧ γ.Homotopic μ)
    {x₀ : X} (hx₀ : x₀ ∈ M_ext) :
    Subsingleton (FundamentalGroup X x₀) := by
  have hloop : ∀ α : Path x₀ x₀, α.Homotopic (Path.refl x₀) := by
    intro α
    choose U hUo hpU a_loc b_loc ha_loc hb_loc cp_loc dp_loc hcp_loc hdp_loc
      τ_loc hc'_loc hd'_loc hseg_loc using hLocal
    have hopen_cov : ∀ t : I, IsOpen (α ⁻¹' U (α t)) := fun t => (hUo (α t)).preimage α.continuous
    have hcov : (univ : Set I) ⊆ ⋃ t : I, α ⁻¹' U (α t) := fun t _ =>
      mem_iUnion.mpr ⟨t, hpU (α t)⟩
    obtain ⟨δ, hδpos, hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen_cov hcov
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      subst hN0
      have : (0 : ℝ) < 2 / δ := div_pos (by norm_num) hδpos
      linarith
    have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hstep_lt : (1 : ℝ) / (N : ℝ) < δ / 2 := by
      have h1 : 2 / δ < (N : ℝ) := hN
      have h2 : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδpos).mp h1
      rw [div_lt_div_iff₀ hNreal (by norm_num : (0 : ℝ) < 2)]
      linarith
    let pt : (k : ℕ) → k ≤ N → I := fun k hk =>
      ⟨(k : ℝ) / (N : ℝ), by positivity, (div_le_one hNreal).mpr (by exact_mod_cast hk)⟩
    have htrans_ext : ∀ {a b c : X} {p : Path a b} {q : Path b c},
        (∀ t, p t ∈ M_ext) → (∀ t, q t ∈ M_ext) → ∀ t, (p.trans q) t ∈ M_ext := by
      intro a b c p q hp hq t
      rw [Path.trans_apply]
      split_ifs with ht
      · have h0 : 0 ≤ 2 * (t : ℝ) := by linarith [t.2.1]
        have h1 : 2 * (t : ℝ) ≤ 1 := by linarith
        simpa [Path.extend, Set.projIcc_of_mem zero_le_one (show 2 * (t : ℝ) ∈ Icc 0 1 from ⟨h0, h1⟩)] using hp ⟨2 * (t : ℝ), h0, h1⟩
      · have h0 : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
        have h1 : 2 * (t : ℝ) - 1 ≤ 1 := by linarith [t.2.2]
        simpa [Path.extend, Set.projIcc_of_mem zero_le_one (show 2 * (t : ℝ) - 1 ∈ Icc 0 1 from ⟨h0, h1⟩)] using hq ⟨2 * (t : ℝ) - 1, h0, h1⟩
    let pref : (k : ℕ) → (hk : k ≤ N) → Path x₀ (α (pt k hk)) := fun k hk =>
      { toFun := fun t => α ⟨(t : ℝ) * (pt k hk : ℝ),
          mul_nonneg t.2.1 (pt k hk).2.1,
          by nlinarith [t.2.1, t.2.2, (pt k hk).2.1, (pt k hk).2.2]⟩
        continuous_toFun := α.continuous.comp (Continuous.subtype_mk
          ((continuous_subtype_val).mul continuous_const) _)
        source' := by
          convert α.source using 2
          ext; simp
        target' := by
          congr 1
          ext; simp }
    let seg : (k : ℕ) → (hk : k < N) → Path (α (pt k hk.le)) (α (pt (k + 1) hk)) := fun k hk =>
      { toFun := fun t => α ⟨(1 - (t : ℝ)) * (pt k hk.le : ℝ) + (t : ℝ) * (pt (k + 1) hk : ℝ),
          by nlinarith [t.2.1, t.2.2, (pt k hk.le).2.1, (pt (k + 1) hk).2.1],
          by nlinarith [t.2.1, t.2.2, (pt k hk.le).2.2, (pt (k + 1) hk).2.2]⟩
        continuous_toFun := α.continuous.comp (Continuous.subtype_mk
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)) _)
        source' := by
          congr 1
          ext; simp
        target' := by
          congr 1
          ext; simp }
    have hpref_succ : ∀ (k : ℕ) (hk : k < N),
        ((pref k hk.le).trans (seg k hk)).Homotopic (pref (k + 1) hk) := by
      intro k hk
      let φ₁ : Path (0 : I) (pt k hk.le) :=
        { toFun := fun t => ⟨(t : ℝ) * (pt k hk.le : ℝ),
            mul_nonneg t.2.1 (pt k hk.le).2.1,
            by nlinarith [t.2.1, t.2.2, (pt k hk.le).2.1, (pt k hk.le).2.2]⟩
          continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
          source' := by ext; simp
          target' := by ext; simp }
      let φ₂ : Path (pt k hk.le) (pt (k + 1) hk) :=
        { toFun := fun t => ⟨(1 - (t : ℝ)) * (pt k hk.le : ℝ) + (t : ℝ) * (pt (k + 1) hk : ℝ),
            by nlinarith [t.2.1, t.2.2, (pt k hk.le).2.1, (pt (k + 1) hk).2.1],
            by nlinarith [t.2.1, t.2.2, (pt k hk.le).2.2, (pt (k + 1) hk).2.2]⟩
          continuous_toFun := Continuous.subtype_mk
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)) _
          source' := by ext; simp
          target' := by ext; simp }
      let ψ : Path (0 : I) (pt (k + 1) hk) :=
        { toFun := fun t => ⟨(t : ℝ) * (pt (k + 1) hk : ℝ),
            mul_nonneg t.2.1 (pt (k + 1) hk).2.1,
            by nlinarith [t.2.1, t.2.2, (pt (k + 1) hk).2.1, (pt (k + 1) hk).2.2]⟩
          continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
          source' := by ext; simp
          target' := by ext; simp }
      have hhomI := (unitInterval_path_homotopic (φ₁.trans φ₂) ψ).map ⟨α, α.continuous⟩
      obtain ⟨H⟩ := hhomI
      refine ⟨{
        toFun := fun x => H x
        continuous_toFun := H.continuous
        map_zero_left := fun t => by
          refine (H.apply_zero t).trans ?_
          show α ((φ₁.trans φ₂) t) = ((pref k hk.le).trans (seg k hk)) t
          rw [Path.trans_apply, Path.trans_apply]
          split_ifs with ht
          · rfl
          · rfl
        map_one_left := fun t => (H.apply_one t).trans rfl
        prop' := fun s t ht => by
          have hp := H.prop' s t ht
          rcases ht with rfl | rfl
          · exact hp.trans (by simp [Path.map, α.source])
          · exact hp.trans (by simp [Path.map])
      }⟩
    have hind : ∀ (k : ℕ) (hk : k ≤ N),
        ∃ (a : X) (_ : a ∈ M_ext) (c : Path a (α (pt k hk))) (μ : Path x₀ a),
          (∀ t, μ t ∈ M_ext) ∧ IsCausal c ∧ (pref k hk).Homotopic (μ.trans c) := by
      intro k
      induction k with
      | zero =>
          intro hk0
          have hα0 : α (pt 0 hk0) = x₀ := by
            have : pt 0 hk0 = 0 := by ext; simp [pt]
            rw [this, α.source]
          have haux : ∀ (y : X) (hy : x₀ = y) (pr : Path x₀ y),
              (∀ t, pr t = x₀) →
              ∃ (a : X) (_ : a ∈ M_ext) (c : Path a y) (μ : Path x₀ a),
                (∀ t, μ t ∈ M_ext) ∧ IsCausal c ∧ pr.Homotopic (μ.trans c) := by
            rintro y rfl pr hpr
            have hpr_eq : pr = Path.refl x₀ := by ext t; exact hpr t
            subst hpr_eq
            obtain ⟨ν0, hν0_ext, hν0_hom⟩ := hCausalTriv (ha_loc x₀) hx₀ (cp_loc x₀) (hcp_loc x₀)
            refine ⟨a_loc x₀, ha_loc x₀, cp_loc x₀, ν0.symm,
              fun t => hν0_ext (unitInterval.symm t), hcp_loc x₀, ?_⟩
            have h1 : (Path.refl x₀).Homotopic (ν0.symm.trans ν0) :=
              (Path.Homotopic.symm_trans ν0).symm
            exact h1.trans (Path.Homotopic.hcomp (Path.Homotopic.refl ν0.symm) hν0_hom.symm)
          refine haux (α (pt 0 hk0)) hα0.symm (pref 0 hk0) fun t => ?_
          have h0 : (⟨(t : ℝ) * (pt 0 hk0 : ℝ), mul_nonneg t.2.1 (pt 0 hk0).2.1,
              by nlinarith [t.2.1, t.2.2, (pt 0 hk0).2.1, (pt 0 hk0).2.2]⟩ : I) = 0 := by
            ext; simp [pt]
          exact (congrArg α h0).trans α.source
      | succ k ih =>
          intro hk1
          have hklt : k < N := hk1
          obtain ⟨ak, hak, ck, μk, hμk_ext, hck_causal, hprefk⟩ := ih hklt.le
          obtain ⟨tc, htc⟩ := hLeb (pt k hklt.le) (mem_univ _)
          let p := α tc
          have hseg_in : ∀ t : I, seg k hklt t ∈ U p := by
            intro t
            apply htc
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
            have hdiff : (1 - (t : ℝ)) * ((k : ℝ) / (N : ℝ)) +
                (t : ℝ) * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ) =
                (t : ℝ) * (1 / (N : ℝ)) := by
              push_cast; ring
            change |(1 - (t : ℝ)) * ((k : ℝ) / (N : ℝ)) +
                (t : ℝ) * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ)| < δ
            rw [hdiff, abs_of_nonneg (mul_nonneg t.2.1 (by positivity))]
            have hle1 : (t : ℝ) * (1 / (N : ℝ)) ≤ 1 * (1 / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right t.2.2 (by positivity)
            linarith
          have hyU : α (pt k hklt.le) ∈ U p := by
            have := hseg_in 0; rwa [(seg k hklt).source] at this
          have hzU : α (pt (k + 1) hklt) ∈ U p := by
            have := hseg_in 1; rwa [(seg k hklt).target] at this
          let τy := τ_loc p (α (pt k hklt.le)) hyU
          let τz := τ_loc p (α (pt (k + 1) hklt)) hzU
          have hseg_hom : (seg k hklt).Homotopic (τy.symm.trans τz) :=
            hseg_loc p hyU hzU (seg k hklt) hseg_in
          obtain ⟨d'y, hd'y_causal, hd'y_hom⟩ := hd'_loc p (α (pt k hklt.le)) hyU
          obtain ⟨c'z, hc'z_causal, hc'z_hom⟩ := hc'_loc p (α (pt (k + 1) hklt)) hzU
          obtain ⟨ν1, hν1_ext, hν1_hom⟩ :=
            hCausalTriv hak (hb_loc p) (ck.trans d'y) (hCausal_trans hck_causal hd'y_causal)
          obtain ⟨ν2, hν2_ext, hν2_hom⟩ :=
            hCausalTriv (ha_loc p) (hb_loc p) ((cp_loc p).trans (dp_loc p))
              (hCausal_trans (hcp_loc p) (hdp_loc p))
          let μnext : Path x₀ (a_loc p) := μk.trans (ν1.trans ν2.symm)
          have hμnext_ext : ∀ t, μnext t ∈ M_ext :=
            htrans_ext hμk_ext (htrans_ext hν1_ext fun t => hν2_ext (unitInterval.symm t))
          refine ⟨a_loc p, ha_loc p, c'z, μnext, hμnext_ext, hc'z_causal, ?_⟩
          have hcore : (ck.trans (τy.symm.trans τz)).Homotopic ((ν1.trans ν2.symm).trans c'z) := by
            have h1 : (ck.trans (τy.symm.trans τz)).Homotopic
                (ck.trans (τy.symm.trans ((Path.refl p).trans τz))) :=
              Path.Homotopic.hcomp (Path.Homotopic.refl ck)
                (Path.Homotopic.hcomp (Path.Homotopic.refl τy.symm)
                  (Path.Homotopic.refl_trans τz).symm)
            have h2 : ((Path.refl p).trans τz).Homotopic
                (((dp_loc p).trans (dp_loc p).symm).trans (((cp_loc p).symm.trans (cp_loc p)).trans τz)) := by
              have ha := (Path.Homotopic.trans_symm (dp_loc p)).symm
              have hb := (Path.Homotopic.symm_trans (cp_loc p)).symm
              have hc := Path.Homotopic.hcomp hb (Path.Homotopic.refl τz)
              have hd := (Path.Homotopic.refl_trans τz).symm.trans hc
              exact (Path.Homotopic.refl_trans τz).trans
                ((Path.Homotopic.refl_trans τz).symm.trans (Path.Homotopic.hcomp ha hd))
            have h12 : (ck.trans (τy.symm.trans τz)).Homotopic
                (ck.trans (τy.symm.trans
                  (((dp_loc p).trans (dp_loc p).symm).trans (((cp_loc p).symm.trans (cp_loc p)).trans τz)))) :=
              h1.trans (Path.Homotopic.hcomp (Path.Homotopic.refl ck)
                (Path.Homotopic.hcomp (Path.Homotopic.refl τy.symm) h2))
            -- Reassociate in `Path.Homotopic.Quotient` using explicit `Path.Homotopic.Quotient.trans`
            let QT := @Path.Homotopic.Quotient.trans X _
            have hreassoc : (ck.trans (τy.symm.trans
                  (((dp_loc p).trans (dp_loc p).symm).trans (((cp_loc p).symm.trans (cp_loc p)).trans τz)))).Homotopic
                (((ck.trans (τy.symm.trans (dp_loc p))).trans
                  ((dp_loc p).symm.trans (cp_loc p).symm)).trans
                  ((cp_loc p).trans τz)) := by
              refine @Quotient.exact _ (Path.Homotopic.setoid _ _) _ _ ?_
              change QT ⟦ck⟧ (QT ⟦τy.symm⟧ (QT (QT ⟦dp_loc p⟧ ⟦(dp_loc p).symm⟧)
                  (QT (QT ⟦(cp_loc p).symm⟧ ⟦cp_loc p⟧) ⟦τz⟧))) =
                QT (QT (QT ⟦ck⟧ (QT ⟦τy.symm⟧ ⟦dp_loc p⟧))
                  (QT ⟦(dp_loc p).symm⟧ ⟦(cp_loc p).symm⟧))
                  (QT ⟦cp_loc p⟧ ⟦τz⟧)
              simp only [QT, Path.Homotopic.Quotient.trans_assoc]
            have hleft : (ck.trans (τy.symm.trans (dp_loc p))).Homotopic ν1 :=
              (Path.Homotopic.hcomp (Path.Homotopic.refl ck) hd'y_hom).trans hν1_hom
            have hmid : ((dp_loc p).symm.trans (cp_loc p).symm).Homotopic ν2.symm := by
              have hrev : ((dp_loc p).symm.trans (cp_loc p).symm).Homotopic
                  ((cp_loc p).trans (dp_loc p)).symm := by
                refine @Quotient.exact _ (Path.Homotopic.setoid _ _) _ _ ?_
                let qd : Path.Homotopic.Quotient p (b_loc p) := ⟦dp_loc p⟧
                let qds : Path.Homotopic.Quotient (b_loc p) p := ⟦(dp_loc p).symm⟧
                let qc : Path.Homotopic.Quotient (a_loc p) p := ⟦cp_loc p⟧
                let qcs : Path.Homotopic.Quotient p (a_loc p) := ⟦(cp_loc p).symm⟧
                let qcds : Path.Homotopic.Quotient (b_loc p) (a_loc p) := ⟦((cp_loc p).trans (dp_loc p)).symm⟧
                have hc1 : QT qds qd = Path.Homotopic.Quotient.refl (b_loc p) :=
                  Quotient.sound (Path.Homotopic.symm_trans (dp_loc p))
                have hc2 : QT qcs qc = Path.Homotopic.Quotient.refl p :=
                  Quotient.sound (Path.Homotopic.symm_trans (cp_loc p))
                have hc3 : QT (QT qc qd) qcds = Path.Homotopic.Quotient.refl (a_loc p) :=
                  Quotient.sound (Path.Homotopic.trans_symm ((cp_loc p).trans (dp_loc p)))
                change QT qds qcs = qcds
                calc QT qds qcs
                    = QT (QT qds qcs) (Path.Homotopic.Quotient.refl (a_loc p)) :=
                        (Path.Homotopic.Quotient.trans_refl _).symm
                  _ = QT (QT qds qcs) (QT (QT qc qd) qcds) := by rw [hc3]
                  _ = QT (QT (QT qds (QT qcs qc)) qd) qcds := by
                        simp only [QT, Path.Homotopic.Quotient.trans_assoc]
                  _ = QT (QT qds qd) qcds := by
                        have htr : QT qds (Path.Homotopic.Quotient.refl p) = qds :=
                          Path.Homotopic.Quotient.trans_refl qds
                        rw [hc2, htr]
                  _ = QT (Path.Homotopic.Quotient.refl (b_loc p)) qcds := by rw [hc1]
                  _ = qcds := Path.Homotopic.Quotient.refl_trans _
              exact hrev.trans hν2_hom.symm₂
            have hfin : (((ck.trans (τy.symm.trans (dp_loc p))).trans
                  ((dp_loc p).symm.trans (cp_loc p).symm)).trans
                  ((cp_loc p).trans τz)).Homotopic ((ν1.trans ν2.symm).trans c'z) :=
              Path.Homotopic.hcomp (Path.Homotopic.hcomp hleft hmid) hc'z_hom
            exact (h12.trans hreassoc).trans hfin
          have hstep1 : (pref (k + 1) hklt).Homotopic ((μk.trans ck).trans (τy.symm.trans τz)) :=
            (hpref_succ k hklt).symm.trans (Path.Homotopic.hcomp hprefk hseg_hom)
          have hstep2 : ((μk.trans ck).trans (τy.symm.trans τz)).Homotopic
              (μk.trans (ck.trans (τy.symm.trans τz))) :=
            Path.Homotopic.trans_assoc μk ck (τy.symm.trans τz)
          have hstep3 : (μk.trans (ck.trans (τy.symm.trans τz))).Homotopic
              (μk.trans ((ν1.trans ν2.symm).trans c'z)) :=
            Path.Homotopic.hcomp (Path.Homotopic.refl μk) hcore
          have hstep4 : (μk.trans ((ν1.trans ν2.symm).trans c'z)).Homotopic (μnext.trans c'z) :=
            (Path.Homotopic.trans_assoc μk (ν1.trans ν2.symm) c'z).symm
          exact ((hstep1.trans hstep2).trans hstep3).trans hstep4
    obtain ⟨aN, haN, cN, μN, hμN_ext, hcN_causal, hprefN⟩ := hind N le_rfl
    have hαN : α (pt N le_rfl) = x₀ := by
      have : pt N le_rfl = 1 := by ext; simp [pt, div_self hNreal.ne']
      rw [this, α.target]
    have hfinish : ∀ (y : X) (pr : Path x₀ y) (c : Path aN y),
        x₀ = y → (∀ t, pr t = α t) → IsCausal c → Path.Homotopic pr (μN.trans c) →
          Path.Homotopic α (Path.refl x₀) := by
      rintro y pr c rfl hpr hc hhom
      have hpr_eq : pr = α := by ext t; exact hpr t
      rw [hpr_eq] at hhom
      obtain ⟨νN, hνN_ext, hνN_hom⟩ := hCausalTriv haN hx₀ c hc
      have hloop_ext : ∀ t, (μN.trans νN) t ∈ M_ext := htrans_ext hμN_ext hνN_ext
      have hα_hom_loop : Path.Homotopic α (μN.trans νN) :=
        hhom.trans (Path.Homotopic.hcomp (Path.Homotopic.refl μN) hνN_hom)
      exact hα_hom_loop.trans (hExtSimplyConn x₀ hx₀ (μN.trans νN) hloop_ext)
    refine hfinish (α (pt N le_rfl)) (pref N le_rfl) cN hαN.symm (fun t => ?_) hcN_causal hprefN
    show α _ = α t
    congr 1
    ext
    simp [pt, div_self hNreal.ne']
  constructor
  intro g₁ g₂
  have h1 : g₁.toPath = g₂.toPath := by
    refine Quotient.inductionOn₂ g₁.toPath g₂.toPath fun α₁ α₂ => ?_
    exact Quotient.sound ((hloop α₁).trans (hloop α₂).symm)
  exact congrArg FundamentalGroup.fromPath h1

/-- §3.3 Five-dimensional null-geodesic index-sum negativity:
If the sum of the three screen index forms satisfies
`∑ i : Fin 3, I_i = θ_init - θ_final - ∫ s in 0..L, ric s`
with `θ_init < 0`, `θ_final > 0`, and null convergence `0 ≤ ric s` on `[0, L]` (`0 ≤ L`),
then at least one screen variation has strictly negative index `I_i < 0`. -/
theorem null_index_sum_neg {L : ℝ} (hL : 0 ≤ L)
    (I_val : Fin 3 → ℝ) (θ_init θ_final : ℝ) (ric : ℝ → ℝ)
    (hSum : ∑ i : Fin 3, I_val i = θ_init - θ_final - ∫ s in (0 : ℝ)..L, ric s)
    (hInit : θ_init < 0) (hFinal : 0 < θ_final)
    (hRic : ∀ s ∈ Icc 0 L, 0 ≤ ric s) :
    ∃ i : Fin 3, I_val i < 0 := by
  have hint : 0 ≤ ∫ s in (0 : ℝ)..L, ric s :=
    intervalIntegral.integral_nonneg hL hRic
  have hneg : ∑ i : Fin 3, I_val i < 0 := by linarith
  by_contra hall
  push Not at hall
  have hge : 0 ≤ ∑ i : Fin 3, I_val i := Finset.sum_nonneg fun i _ => hall i
  linarith

/-- §3.3 Longitudinal second-variation shift producing a uniform negative second-order
squared speed: given continuous `q : ℝ → ℝ` on `[0, L]` (`0 < L`) with negative total index
`I_tot = ∫ s in 0..L, q s < 0`, the shift `h(s) = (1/2) (∫ t in 0..s, q t - (I_tot / L) * s)`
vanishes at both endpoints `0` and `L` and satisfies `q s - 2 h'(s) = I_tot / L < 0`
everywhere on `(0, L)`. -/
theorem timelike_variation_shift_of_neg_index {L : ℝ} (hL : 0 < L)
    (q : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 L))
    (hI : ∫ s in (0 : ℝ)..L, q s < 0) :
    ∃ h : ℝ → ℝ, h 0 = 0 ∧ h L = 0 ∧
      ∀ s ∈ Ioo 0 L, HasDerivAt h ((q s - (∫ t in (0 : ℝ)..L, q t) / L) / 2) s ∧
        q s - 2 * ((q s - (∫ t in (0 : ℝ)..L, q t) / L) / 2) < 0 := by
  let Itot : ℝ := ∫ t in (0 : ℝ)..L, q t
  let h : ℝ → ℝ := fun s => (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..s, q t) - (Itot / L) * s)
  refine ⟨h, ?_, ?_, ?_⟩
  · simp [h]
  · simp only [h, Itot]
    rw [div_mul_cancel₀ _ hL.ne', sub_self, mul_zero]
  · intro s hs
    have hcont_at : ContinuousAt q s := hq.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hint_on : IntervalIntegrable q MeasureTheory.volume 0 s :=
      (hq.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hmeas := (hq.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioo s
    have h1 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, q t) (q s) s :=
      intervalIntegral.integral_hasDerivAt_right hint_on (hmeas hs) hcont_at
    have h2 : HasDerivAt (fun x => (Itot / L) * x) (Itot / L) s := by
      simpa using (hasDerivAt_id s).const_mul (Itot / L)
    have h3 : HasDerivAt h ((q s - Itot / L) / 2) s := by
      have := (h1.sub h2).const_mul (1 / 2 : ℝ)
      convert this using 1
      ring
    refine ⟨h3, ?_⟩
    have hval : q s - 2 * ((q s - Itot / L) / 2) = Itot / L := by ring
    rw [hval]
    exact div_neg_of_neg_of_pos hI hL

/-- §3.3 Asymptotic radial convexity along a spatial null-ray projection `Z : ℝ → ℝ⁴`:
if `Z` has first derivative `Z' s` and second derivative `a` at `s`, and `‖a‖ * ‖Z s‖ < ‖Z' s‖^2`,
then `d²/ds² (‖Z‖²) = 2 (‖Z' s‖² + ⟪Z s, a⟫) > 0`. -/
theorem asymptotic_null_radial_convexity
    {Z Z' : ℝ → EuclideanSpace ℝ (Fin 4)} {s : ℝ} {a : EuclideanSpace ℝ (Fin 4)}
    (hZ : ∀ᶠ t in 𝓝 s, HasDerivAt Z (Z' t) t)
    (hZ' : HasDerivAt Z' a s)
    (hdom : ‖a‖ * ‖Z s‖ < ‖Z' s‖ ^ 2) :
    HasDerivAt (fun t => 2 * @inner ℝ _ _ (Z t) (Z' t))
      (2 * (‖Z' s‖ ^ 2 + @inner ℝ _ _ (Z s) a)) s ∧
    0 < 2 * (‖Z' s‖ ^ 2 + @inner ℝ _ _ (Z s) a) := by
  have hZs : HasDerivAt Z (Z' s) s := hZ.self_of_nhds
  have hinner : HasDerivAt (fun t => @inner ℝ _ _ (Z t) (Z' t))
      (@inner ℝ _ _ (Z s) a + @inner ℝ _ _ (Z' s) (Z' s)) s := hZs.inner ℝ hZ'
  have hderiv : HasDerivAt (fun t => 2 * @inner ℝ _ _ (Z t) (Z' t))
      (2 * (‖Z' s‖ ^ 2 + @inner ℝ _ _ (Z s) a)) s := by
    have := hinner.const_mul (2 : ℝ)
    simpa [real_inner_self_eq_norm_sq, add_comm] using this
  refine ⟨hderiv, ?_⟩
  have hcs : |@inner ℝ _ _ (Z s) a| ≤ ‖Z s‖ * ‖a‖ := abs_real_inner_le_norm (Z s) a
  have hneg : -(‖a‖ * ‖Z s‖) ≤ @inner ℝ _ _ (Z s) a := by
    have := (abs_le.mp hcs).1
    linarith [mul_comm ‖Z s‖ ‖a‖]
  linarith

end TopologicalCensorship

end

end TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace
