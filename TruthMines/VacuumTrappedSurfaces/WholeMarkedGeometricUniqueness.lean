module

public import TruthMines.Core.Geometry.Lorentzian.NeighborhoodGluing
public import TruthMines.VacuumTrappedSurfaces.EmbeddedGeometricUniqueness
/-!
# Geometric uniqueness near the whole marked vacuum hypersurface

For spacelike markings in second-countable Hausdorff spacetimes the
pointwise comparison germs glue to one genuine isometry along the entire
initial surface. Global hyperbolicity of a smaller neighborhood is separate.
-/
@[expose] public section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
noncomputable section
set_option autoImplicit false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S M N : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
  {G : LorentzianMetric I₄ M} {H : LorentzianMetric I₄ N}

private theorem lift_open_slice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X → Y} (emb : Topology.IsInducing a) (D : Set X) (od : IsOpen D)
    (P : Set Y) (op : IsOpen P) (sub : D ⊆ a ⁻¹' P) :
    ∃ U : Set Y, IsOpen U ∧ U ⊆ P ∧ ∀ s, a s ∈ U ↔ s ∈ D := by
  obtain ⟨Q, oq, eq⟩ := emb.isOpen_iff.1 od
  have dq (s : X) : a s ∈ Q ↔ s ∈ D := by
    change s ∈ a ⁻¹' Q ↔ s ∈ D
    rw [eq]
  refine ⟨P ∩ Q, op.inter oq, inter_subset_left, ?_⟩
  intro s
  exact ⟨fun h => (dq s).1 h.2, fun h => ⟨sub h, (dq s).2 h⟩⟩

/-- Single identification in open neighborhoods of the entire embedded initial
hypersurfaces, with no compactness or globally fixed collar width. In addition
to preserving the markings and their normals, it is unique as a germ *along
the whole marking*. This conclusion does not yet say the neighborhoods are
globally hyperbolic. -/
theorem marked_vacuum_developments_isometric_near_initial_surface
    [SecondCountableTopology M] [T2Space M] [Nonempty M]
    [SecondCountableTopology N] [T2Space N] [Nonempty N]
    (m : SpacelikeMarking G S) (n : SpacelikeMarking H S)
    (vg : G.IsVacuum) (vh : H.IsVacuum)
    (first : ∀ s : S, ∀ v w : TangentSpace I₃ s,
      G.sliceFlat I₃ m.map s v w = H.sliceFlat I₃ n.map s v w)
    (K : ∀ s : S, TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (km : m.HasSecondForm K) (kn : n.HasSecondForm K) :
    ∃ E : OpenPartialHomeomorph M N, range m.map ⊆ E.source ∧ range n.map ⊆ E.target ∧
      G.IsLocalIsometry H E ∧ (∀ p, PreservesMarkingAt m n E p) ∧
      ∀ F : OpenPartialHomeomorph M N, range m.map ⊆ F.source → G.IsLocalIsometry H F →
        (∀ p, PreservesMarkingAt m n F p) → ∃ U : Set M, IsOpen U ∧ range m.map ⊆ U ∧
          U ⊆ E.source ∩ F.source ∧ EqOn (E : M → N) (F : M → N) U := by
  classical
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace Vec3 S
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Vec4 M
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace Vec4 N
  have cm := NeighborhoodGluing.locallyClosed_range_of_locallyCompact m.embedded.isEmbedding.toIsInducing
  have cn := NeighborhoodGluing.locallyClosed_range_of_locallyCompact n.embedded.isEmbedding.toIsInducing
  choose e point iso mark uniq using fun s : S =>
    marked_vacuum_developments_locally_isometric m n vg vh s first K km kn
  let D (i : S) : Set S := {s | m.map s ∈ (e i).source ∧ n.map s ∈ (e i).target ∧
    PreservesMarkingAt m n (e i) s}
  have od (i : S) : IsOpen (D i) := by
    apply isOpen_iff_mem_nhds.2
    intro s hs
    have hs' : m.map s ∈ (e i).source ∧ n.map s ∈ (e i).target ∧ PreservesMarkingAt m n (e i) s := hs
    filter_upwards [m.embedded.contMDiff.continuous.continuousAt.tendsto ((e i).open_source.mem_nhds hs'.1),
      n.embedded.contMDiff.continuous.continuousAt.tendsto ((e i).open_target.mem_nhds hs'.2.1),
      hs'.2.2.1.eventually_nhds, hs'.2.2.2.eventually_nhds] with q qs qt qm qn
    exact ⟨qs, qt, qm, qn⟩
  have diag (s : S) : s ∈ D s := by
    have eq : e s (m.map s) = n.map s := (mark s).1.self_of_nhds
    exact ⟨point s, eq ▸ (e s).map_source (point s), mark s⟩
  choose u ou us iu using fun i : S => lift_open_slice m.embedded.isEmbedding.toIsInducing
    (D i) (od i) (e i).source (e i).open_source (fun _ h => h.1)
  choose v ov vt iv using fun i : S => lift_open_slice n.embedded.isEmbedding.toIsInducing
    (D i) (od i) (e i).target (e i).open_target (fun _ h => h.2.1)
  have cover (s : S) : ∃ i, m.map s ∈ u i := ⟨s, (iu s s).2 (diag s)⟩
  have pairing (i s : S) : m.map s ∈ u i ↔ n.map s ∈ v i := (iu i s).trans (iv i s).symm
  have fix (i s : S) (h : m.map s ∈ u i) : e i (m.map s) = n.map s :=
    ((iu i s).1 h).2.2.1.self_of_nhds
  have agree (s i : S) (hi : m.map s ∈ u i) (j : S) (hj : m.map s ∈ u j) :
      (e i : M → N) =ᶠ[𝓝 (m.map s)] (e j : M → N) :=
    (uniq s (e i) (us i hi) (iso i) ((iu i s).1 hi).2.2).symm.trans
      (uniq s (e j) (us j hj) (iso j) ((iu j s).1 hj).2.2)
  obtain ⟨E, em, en, loc, inv, allE, _⟩ :=
    NeighborhoodGluing.glue_partial_homeomorphs_along_markings
      m.map n.map cm cn e u v ou ov us vt cover pairing fix agree
  have Eiso : G.IsLocalIsometry H E := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, xi, eq⟩ := loc x hx
      exact (((iso i).1.contMDiffAt ((e i).open_source.mem_nhds (us i xi))).congr_of_eventuallyEq eq).contMDiffWithinAt
    · intro y hy
      obtain ⟨i, yi, eq⟩ := inv y hy
      exact (((iso i).2.1.contMDiffAt ((e i).open_target.mem_nhds (vt i yi))).congr_of_eventuallyEq eq).contMDiffWithinAt
    · intro x hx v' w'
      obtain ⟨i, xi, eq⟩ := loc x hx
      have atx : E x = e i x := eq.self_of_nhds
      have jet (z : TangentSpace I₄ x) :
          mfderiv I₄ I₄ (E : M → N) x z = mfderiv I₄ I₄ (e i : M → N) x z :=
        congrArg (fun w : TangentBundle I₄ N => (w.2 : Vec4))
          (LorentzianMetric.tangentMap_congr_germ (I := I₄) (J := I₄) eq z)
      let V : Vec4 := mfderiv I₄ I₄ (e i : M → N) x v'
      let W : Vec4 := mfderiv I₄ I₄ (e i : M → N) x w'
      calc
        _ = H.form (E x) V W := by simp only [jet]; rfl
        _ = H.form (e i x) V W := congrArg (fun q : N => H.form q V W) atx
        _ = _ := (iso i).2.2 x (us i xi) v' w'
  have Emark (s : S) : PreservesMarkingAt m n E s := by
    have eq := allE s s ((iu s s).2 (diag s))
    have along := m.embedded.contMDiff.continuous.continuousAt (x := s) |>.tendsto
    have compEq : (E : M → N) ∘ m.map =ᶠ[𝓝 s] (e s : M → N) ∘ m.map := along eq
    refine ⟨compEq.trans (mark s).1, ?_⟩
    filter_upwards [along eq.eventually_nhds, (mark s).2] with q eqn h
    exact (LorentzianMetric.tangentMap_congr_germ (I := I₄) (J := I₄) eqn (m.normal q)).trans h
  refine ⟨E, em, en, Eiso, Emark, ?_⟩
  intro F fm Fiso Fmark
  let U : Set M := (E.source ∩ F.source) ∩ {x | (E : M → N) =ᶠ[𝓝 x] (F : M → N)}
  have oeq : IsOpen {x | (E : M → N) =ᶠ[𝓝 x] (F : M → N)} :=
    isOpen_iff_mem_nhds.2 fun _ h => h.eventually_nhds
  refine ⟨U, (E.open_source.inter F.open_source).inter oeq, ?_, inter_subset_left, ?_⟩
  · rintro _ ⟨s, rfl⟩
    have pp := mem_range_self s (f := m.map)
    exact ⟨⟨em pp, fm pp⟩, (uniq s E (em pp) Eiso (Emark s)).symm.trans
      (uniq s F (fm pp) Fiso (Fmark s))⟩
  · intro x hx
    exact hx.2.self_of_nhds

end
end TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
