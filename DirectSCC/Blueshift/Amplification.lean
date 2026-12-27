module

public import DirectSCC.Blueshift.Signal
public import DirectSCC.Blueshift.Arrival

/-! # Unbounded normalized blueshift in every end of unbounded visibility -/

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

variable {i : Fin E.numEnds}

/-- The observable is an actual, future-directed, affinely parametrized null
signal. Its frequency ratio is computed using the initial unit normal and
the velocity of the observer, without reparametrizing the null ray. -/
def receives (g : Geometry Vec4 M) (m : SpacelikeMarking g.G Vec3 S)
    (i : Fin E.numEnds) (x : ℝ → M) (t : ℝ) (z : Vec3) (b : ℝ) : Prop :=
  let F := position E m i
  let n := emitter E m i z
  (∀ y, g.T.Causal (F y) (x t) → ‖y‖ ≤ ‖z‖) ∧
    (∃ k, nullSignal g F x t z k) ∧
    ∀ k, nullSignal g F x t z k → blueshift g F x t z n k b

def failureOfBound (g : Geometry Vec4 M) (m : SpacelikeMarking g.G Vec3 S)
    (i : Fin E.numEnds) (x : ℝ → M) : Prop :=
  ∀ (B b : ℝ → ℝ) (C : ℝ), (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt B (b t) t ∧ 0 ≤ b t ∧
    0 ≤ B t ∧ B t ≤ C) → ∀ s ∈ Ioo (0:ℝ) 1, ∀ L : ℝ,
    ∃ t ∈ Ioo s 1, ∃ z : Vec3, L < ‖z‖ ∧ receives g m i x t z (b t)

variable {m' : SpacelikeMarking g.G Vec3 S}

theorem amplify (D : IsGloballyHyperbolicVacuumDevelopment4 d.toVacuumInitialData g.G g.T m')
    (hx : g.T.IsFutureTimelikeCurveOn (Ioo 0 1) x)
    (h : distant g.T (position E m' i) x) :
    failureOfBound g m' i x := by
  intro B b C hb a ha L
  have hc : ContinuousOn B (Ioo 0 1) :=
    fun _ ht => (hb _ ht).1.continuousAt.continuousWithinAt
  obtain ⟨R,hR⟩ := end_regular d i
  obtain ⟨t,ht,z,hz,hh,hmax⟩ :=
    late_contact D i hx h hc (fun t ht => (hb t ht).2.2) ha (max R L)
  obtain ⟨hz',hz''⟩ := max_lt_iff.mp hz
  have hm : t ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans ht.1,ht.2⟩
  refine ⟨t,ht,z,hz'',hmax,?_⟩
  exact at_contact (g := g) ⟨D.strongly_causal,D.compact_diamonds⟩ hh
    (end_frame D i hR hz'.le) (hx.1.contMDiffAt (isOpen_Ioo.mem_nhds hm))
    (hb t hm).1 (hb t hm).2.1

omit [T2Space S] [SecondCountableTopology M] [ConnectedSpace M] in
theorem high_frequency (hh : failureOfBound g m' i x)
    (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) (L K : ℝ) (hk : 0 ≤ K) :
    ∃ t ∈ Ioo s 1, ∃ z : Vec3, L < ‖z‖ ∧ receives g m' i x t z (4*K) := by
  refine hh (fun t => 4*K*t) (fun _ => 4*K) (4*K) ?_ s hs L
  intro t ht
  exact ⟨by simpa using (hasDerivAt_id' t).const_mul (4*K),by positivity,
    mul_nonneg (by positivity) ht.1.le,mul_le_of_le_one_right (by positivity) ht.2.le⟩

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
