module

public import DirectSCC.Blueshift.EndFrame
public import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalCompactness

/-! # Compact initial footprints and bounded reception at each finite time -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow
open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M]
  [IsManifold 𝓘(ℝ,Vec4) ∞ M] [T2Space M]
local notation "TM" => TangentBundle 𝓘(ℝ,Vec4) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable {G : LorentzianMetric 𝓘(ℝ,Vec4) M} {T : TimeOrientation G}
  {g : Geometry Vec4 M} {F : Vec3 → M} {x : ℝ → M} {p : M} {z w : Vec3} {k n : Vec4}
  {s t b : ℝ}

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Vec3 S]
  [IsManifold 𝓘(ℝ,Vec3) ∞ S] {E : AsymptoticallyFlatStructure3 S}
  {d : AsymptoticallyFlatVacuumData3 E} {m : SpacelikeMarking G Vec3 S}
variable [SecondCountableTopology M] [ConnectedSpace M]

variable (D : IsGloballyHyperbolicVacuumDevelopment4 d.toVacuumInitialData G T m)
    (i : Fin E.numEnds)

open MGHD

def foot (T : TimeOrientation G) (m : SpacelikeMarking G Vec3 S) (p : M) : Set S :=
  {y | T.Causal (m.map y) p}

include D in
lemma compact_foot (p : M) : IsCompact (foot T m p) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Vec4 M
  rw [m.embedded.isEmbedding.isCompact_iff]
  have h : m.map '' foot T m p = T.causalPast {p} ∩ range m.map := by
    ext q
    constructor
    · rintro ⟨y,h,rfl⟩
      exact ⟨⟨p,rfl,h⟩,y,rfl⟩
    · rintro ⟨⟨q,rfl,h⟩,y,rfl⟩
      exact ⟨y,h,rfl⟩
  rw [h]
  exact isCompact_causalPast_inter_cauchy T D.strongly_causal D.compact_diamonds
    D.achronal_slice D.cauchy_slice p

omit [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [T2Space S] in
lemma end_bounded {A : Set S} (ha : IsCompact A) :
    ∃ r : ℝ, ∀ z : Vec3, (E.endChart i).symm z ∈ A → ‖z‖ ≤ r := by
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp
    (E.endChart_cocompact i (show Aᶜ ∈ cocompact S from ha.compl_mem_cocompact))
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:Vec3)).mp hK.isBounded
  refine ⟨r,fun z hz => ?_⟩
  have hk : z ∈ K := by
    by_contra hn
    exact h hn hz
  simpa [Metric.mem_closedBall] using hr hk

include D in
lemma bounded_at (p : M) :
    ∃ R : ℝ, ∀ z : Vec3, T.Causal (position E m i z) p → ‖z‖ ≤ R :=
  end_bounded i (compact_foot D p)

omit [SecondCountableTopology M] [ConnectedSpace M] [T2Space M] in
lemma chronology (hx : T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (hs : 0 < s) (ht : t < 1) (hst : s < t) : T.Chronological (x s) (x t) := by
  have hi : Icc s t ⊆ Ioo (0:ℝ) 1 := fun _ h => ⟨hs.trans_le h.1,h.2.trans_lt ht⟩
  let P : SmoothCurvePiece I₄ (x s) (x t) :=
    ⟨s,t,hst,x,rfl,rfl,fun _ h => hx.1.contMDiffAt (isOpen_Ioo.mem_nhds (hi h))⟩
  exact Relation.TransGen.single ⟨P,hx.mono hi⟩

omit [SecondCountableTopology M] [ConnectedSpace M] [T2Space M] in
lemma follow (hx : T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (hs : 0 < s) (ht : t < 1) (hst : s ≤ t) : T.Causal (x s) (x t) := by
  rcases hst.eq_or_lt with h|h
  · subst t
    exact Relation.ReflTransGen.refl
  exact (chronology hx hs ht h).causal

def visible (T : TimeOrientation G) (F : Vec3 → M) (x : ℝ → M) (s t R : ℝ) :
    Set (ℝ × Vec3) :=
  {y | y.1 ∈ Icc s t ∧ R ≤ ‖y.2‖ ∧ T.Causal (F y.2) (x y.1)}

include D in
lemma compact_visible (hx : T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (hs : 0 < s) (ht : t < 1) {R : ℝ} (hR : E.R₀ + 1 ≤ R) :
    IsCompact (visible T (position E m i) x s t R) := by
  let A := Icc s t ×ˢ {y : Vec3 | R ≤ ‖y‖}
  have hA : IsClosed A := isClosed_Icc.prod (isClosed_le continuous_const continuous_norm)
  let F := position E m i
  let Y := fun p : ℝ × Vec3 => (F p.2,x p.1)
  have hy : ContinuousOn Y A := by
    intro p hp
    have h₁ : ContinuousAt F p.2 := m.embedded.contMDiff.continuous.continuousAt.comp
      ((E.endChart i).continuousAt_symm (in_chart i (hR.trans hp.2)))
    have h₂ := hx.1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds
      (show p.1 ∈ Ioo 0 1 from ⟨hs.trans_le hp.1.1,hp.1.2.trans_lt ht⟩))
    exact ((h₁.comp continuous_snd.continuousAt).prodMk
      (h₂.comp continuous_fst.continuousAt)).continuousWithinAt
  have hc : IsClosed (visible T F x s t R) := by
    have h := hy.preimage_isClosed_of_isClosed hA
      (globallyHyperbolic_causal_simplicity D.strongly_causal D.compact_diamonds).2
    have he : visible T F x s t R = A ∩ Y ⁻¹' {p : M × M | T.Causal p.1 p.2} := by
      ext p
      exact and_assoc.symm
    rwa [he]
  obtain ⟨L,hl⟩ := bounded_at D i (x t)
  refine ((show IsCompact (Icc s t) from isCompact_Icc).prod (isCompact_closedBall (0:Vec3) L)).of_isClosed_subset hc ?_
  rintro ⟨a,y⟩ ⟨ha,_,hy⟩
  refine ⟨ha,?_⟩
  have hle := hl y (Relation.ReflTransGen.trans hy (follow hx (hs.trans_le ha.1) ht ha.2))
  simpa [Metric.mem_closedBall] using hle

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
