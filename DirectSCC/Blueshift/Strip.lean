module

public import DirectSCC.Blueshift.Patch

/-! # Openness of reception and a common compact initial footprint -/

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

variable (C : Collar G T) (m : SpacelikeMarking G Vec3 S)
  {V : Set Vec3}

def catches (i : Fin E.numEnds) (n : ℕ) : Set Vec3 :=
  {y ∈ labels C | ∃ t ∈ Ioo (0:ℝ) 1, ∃ z, (n:ℝ) < ‖z‖ ∧
    T.Causal (position E m i z) (observer C y t)}

omit [T2Space M] [T2Space S] in
lemma open_catches (i : Fin E.numEnds) (n : ℕ) : IsOpen (catches C m i n) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨hy,t,ht,z,hz,hc⟩
  obtain ⟨r,hr,hr'⟩ := exists_between ht.2
  have hi : r ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hr,hr'⟩
  have hh := hc.trans_chronological (chronology (timelike C hy) ht.1 hr' hr)
  have hl : IsOpen (labels C) := Metric.isOpen_ball
  have ho := (transverse C r hi).continuousAt (hl.mem_nhds hy)
  filter_upwards [hl.mem_nhds hy,ho.eventually hh.eventually_right] with v hv ha
  exact ⟨hv,r,hi,z,hz,ha.causal⟩

def boundedStrip (V : Set Vec3) : Prop :=
  ∃ K, IsCompact K ∧ ∀ y ∈ V, ∀ t ∈ Ioo (0:ℝ) 1, foot T m (observer C y t) ⊆ K

omit [T2Space M] [T2Space S] in
lemma common_bound (E : AsymptoticallyFlatStructure3 S)
    (hv : V ⊆ labels C) (h : ∀ i : Fin E.numEnds, ∃ n, Disjoint V (catches C m i n)) :
    boundedStrip C m V := by
  let A := {p | ∃ y ∈ V, ∃ t ∈ Ioo (0:ℝ) 1, p ∈ foot T m (observer C y t)}
  have hh (i : Fin E.numEnds) : ∃ r : ℝ, ∀ z : Vec3,
      (E.endChart i).symm z ∈ A → ‖z‖ ≤ r := by
    obtain ⟨n,hn⟩ := h i
    refine ⟨n,?_⟩
    rintro z ⟨y,hy,t,ht,hc⟩
    exact le_of_not_gt fun hz =>
      (Set.disjoint_left.mp hn) hy ⟨hv hy,t,ht,z,hz,hc⟩
  obtain ⟨K,hK,h'⟩ := compact_hull E hh
  exact ⟨K,hK,fun y hy t ht _ hp => h' ⟨y,hy,t,ht,hp⟩⟩

omit [T2Space M] [T2Space S] in
lemma hears_end (i : Fin E.numEnds) (h : ∀ n, z ∈ catches C m i n) :
    distant T (position E m i) (observer C z) := by
  intro L
  obtain ⟨n,hn⟩ := exists_nat_gt L
  obtain ⟨_,t,ht,w,hw,hc⟩ := h n
  exact ⟨t,ht,w,hn.trans hw,hc⟩

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
