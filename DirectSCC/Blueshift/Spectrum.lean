module

public import DirectSCC.Blueshift.Velocity

/-! # An unavoidable infinite optical integral in the frozen development -/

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

/-- The derivative is the ordinary derivative, extended by zero at its
exceptional times. No singular part of the variation is being counted. -/
structure Spectrum (g : Geometry Vec4 M) (m : SpacelikeMarking g.G Vec3 S)
    (i : Fin E.numEnds) (x : ℝ → M) (f : ℝ → ℝ) (u R : ℝ) : Prop where
  starts : u ∈ Ioo (0:ℝ) 1
  far : E.R₀ + 1 ≤ R
  outer : front g.T (position E m i) x f u R
  ordered : MonotoneOn f (Ioo u 1)
  realization : ∀ t ∈ Ioo u 1, ∃ z, Outermost g.T (position E m i) x f t z ∧
    ∃ k, nullSignal g (position E m i) x t z k
  law : ∀ᵐ t ∂volume.restrict (Ioo u 1), ∀ z, Outermost g.T (position E m i) x f t z →
    calibrated g (position E m i) x f t z (emitter E m i z)
  divergence : ∀ s ∈ Ioo u 1, (∫⁻ t in Ioo s 1, ENNReal.ofReal (deriv f t)) = ⊤

include D in
theorem spectrum (hx : g.T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (h : distant g.T (position E m' i) x) :
    ∃ u R f, Spectrum g m' i x f u R := by
  obtain ⟨R,hr⟩ := end_regular d i
  obtain ⟨u,hu,f,hf⟩ := start_clock D i hx h hr.1
  have hm := hf.mono hu.1 hx
  refine ⟨u,R,f,hu,hr.1,hf,hm,?_,calibration_ae D i hx hf hu.1 hr,?_⟩
  · intro t ht
    obtain ⟨z,hz,ho⟩ := hf t ht
    have hs := hx.1.contMDiffAt (isOpen_Ioo.mem_nhds
      (show t ∈ Ioo (0:ℝ) 1 from ⟨hu.1.trans ht.1,ht.2⟩))
    have hg : g.GH := ⟨D.strongly_causal,D.compact_diamonds⟩
    exact ⟨z,ho,(at_contact hg (hf.stationary hu.1 hx ht ho) (end_frame D i hr hz.le) hs
      (hasDerivAt_const _ _) le_rfl).1⟩
  intro s hs
  have hi : Ioo s 1 ⊆ Ioo u 1 := Ioo_subset_Ioo hs.1.le le_rfl
  have hl : ∀ r ∈ Ioo s 1, finiteFromLeft f r :=
    fun r h' => every_retreat D i hx hf hu.1 hr r (hi h')
  have hv := covers_tail D i hx h hf hu.1 hr.1 hs hl
  exact infinite_derivative_mass isOpen_Ioo (hm.mono hi) (C := f s)
    (fun t ht => hm hs (hi ht) ht.1.le) hl hv

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
