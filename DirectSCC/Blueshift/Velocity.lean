module

public import DirectSCC.Blueshift.Range
public import DirectSCC.Blueshift.Onset

/-! # The exact frequency law almost everywhere, simultaneously for all maximizers -/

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

variable {m' : SpacelikeMarking g.G Vec3 S}
  (D : IsGloballyHyperbolicVacuumDevelopment4 d.toVacuumInitialData g.G g.T m')
  (i : Fin E.numEnds) {u R : ℝ} {f : ℝ → ℝ}

def calibrated (g : Geometry Vec4 M) (F : Vec3 → M) (x : ℝ → M)
    (f : ℝ → ℝ) (t : ℝ) (z : Vec3) (n : Vec4) : Prop :=
  (∃ k, nullSignal g F x t z k) ∧
  ∀ k, nullSignal g F x t z k →
    blueshift g F x t z n k (deriv f t) ∧
      deriv f t * (-initial g.G F z k z) = 2 * reception g F x t z k

omit [SecondCountableTopology M] [ConnectedSpace M] in
lemma calibrated_at (h : front g.T F x f u R) (hu : 0 < u)
    (hx : g.T.IsFutureTimelikeCurveOn (Ioo 0 1) x) (hg : g.GH)
    (ht : t ∈ Ioo u 1) (hz : Outermost g.T F x f t z) (hf : Frame g.T F z n)
    (hd : DifferentiableAt ℝ f t) : calibrated g F x f t z n := by
  have hs := hx.1.contMDiffAt (isOpen_Ioo.mem_nhds
    (show t ∈ Ioo (0:ℝ) 1 from ⟨hu.trans ht.1,ht.2⟩))
  have hp : 0 ≤ deriv f t := by
    rw [← derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)]
    exact (h.mono hu hx).derivWithin_nonneg
  have hh : touch g.T F x f t z :=
    ⟨hz.pos,hz.reaches,hz.ne,fun w c _ => h.contact ht hz w c⟩
  obtain ⟨he,ha⟩ := at_contact hg hh hf hs hd.hasDerivAt hp
  exact ⟨he,fun k hk => ⟨ha k hk,exact_price h ht hz hf.smooth hs hd.hasDerivAt hk⟩⟩

include D in
lemma every_retreat (hx : g.T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (hf : front g.T (position E m' i) x f u R) (hu : 0 < u)
    (hr : uniformFar d i R) : ∀ t ∈ Ioo u 1, finiteFromLeft f t := by
  intro t ht
  obtain ⟨z,hz,hm⟩ := hf t ht
  exact bounded_retreat hf hu hx ⟨D.strongly_causal,D.compact_diamonds⟩ ht hm
    (end_frame D i hr hz.le)

include D in
lemma calibration_ae (hx : g.T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (hf : front g.T (position E m' i) x f u R) (hu : 0 < u)
    (hr : uniformFar d i R) :
    ∀ᵐ t ∂volume.restrict (Ioo u 1), ∀ z, Outermost g.T (position E m' i) x f t z →
      calibrated g (position E m' i) x f t z (emitter E m' i z) := by
  filter_upwards [regular_ae isOpen_Ioo (hf.mono hu hx),ae_restrict_mem measurableSet_Ioo]
    with t hd ht
  obtain ⟨w,hw,hb⟩ := hf t ht
  intro z hz
  have hs := hw.le.trans (hz.best w hb.reaches)
  exact calibrated_at hf hu hx ⟨D.strongly_causal,D.compact_diamonds⟩ ht hz
    (end_frame D i hr hs) hd

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
