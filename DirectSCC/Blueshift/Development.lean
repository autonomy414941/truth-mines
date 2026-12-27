module

public import DirectSCC.Blueshift.Gain

/-! # The optical integral obstruction for actual bad data -/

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

open MeasureTheory
open scoped ENNReal

def infiniteGain (g : Geometry Vec4 M) (m : SpacelikeMarking g.G Vec3 S)
    (i : Fin E.numEnds) (x : ℝ → M) : Prop :=
  ∃ u ∈ Ioo (0:ℝ) 1, (∀ t ∈ Ioo u 1, ∃ z k, carrier g (position E m i) x t z k) ∧
    ∀ s ∈ Ioo u 1, ∀ H : ℝ → ℝ, (∀ᵐ t ∂volume.restrict (Ioo s 1), ∃ z k,
      carrier g (position E m i) x t z k ∧ gain g m i x t z k ≤ H t) →
        (∫⁻ t in Ioo s 1, ENNReal.ofReal (H t)) = ⊤

variable {m' : SpacelikeMarking g.G Vec3 S} {i : Fin E.numEnds}

theorem gain_obstruction (D : IsGloballyHyperbolicVacuumDevelopment4 d.toVacuumInitialData g.G g.T m')
    (hx : g.T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (h : distant g.T (position E m' i) x) : infiniteGain g m' i x := by
  obtain ⟨u,R,f,hf⟩ := spectrum D i hx h
  refine ⟨u,hf.starts,?_,fun _ hs H hb => hf.large i hs H hb⟩
  intro t ht
  obtain ⟨z,hz,k,hk⟩ := hf.realization t ht
  exact ⟨z,k,hz.best,hz.ne,hk⟩

variable [SecondCountableTopology S] [ConnectedSpace S]

theorem direct_gain (h : d ∈ bad E) :
    ∃ x, Intrinsic (actual d).T x ∧ (pastBounded (actual d).T (mark d) x ∨
      ∃ i : Fin E.numEnds, distant (actual d).T (position E (mark d) i) x ∧
        infiniteGain (actual d) (mark d) i x) := by
  obtain ⟨x,hx,hp|⟨i,hi,_⟩⟩ := bad_observer h
  · exact ⟨x,hx,Or.inl hp⟩
  exact ⟨x,hx,Or.inr ⟨i,hi,gain_obstruction (g := actual d) (d := d)
    (existence d.toVacuumInitialData).toDevelopment hx.future hi⟩⟩

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
