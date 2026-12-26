module

public import DirectSCC.Flow.NoFocal
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.GlobalGauss
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.CausalCharacter
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.TimeSeparation

/-! # Maximal geodesics and their local representatives -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-- Smooth time-oriented metric, with a choice of its smooth Levi-Civita connection. -/
structure Geometry (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] where
  G : LorentzianMetric 𝓘(ℝ,E) M
  T : TimeOrientation G
  D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)
  reg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U
  met : G.toPseudoRiemannianMetric.Compatible D
  tor : D.torsion = 0

namespace Geometry

variable (g : Geometry E M) {p : M} {u : TM} {v w : E} {s t r : ℝ}

abbrev geo := maximalGeodesic g.D g.reg
abbrev times := geodesicTimeDomain g.D g.reg
abbrev phase := (maximalGeodesicFlow g.D g.reg).flow
abbrev exp := fiberExponential g.D g.reg

def domain (p : M) : Set E := {z | TotalSpace.mk' E p z ∈ exponentialDomain g.D g.reg}

lemma domain_open (p : M) : IsOpen (g.domain p) :=
  (exponentialDomain_open g.D g.reg).preimage (fiberEmbedding_smooth p).continuous

lemma domain_zero (p : M) : (0 : E) ∈ g.domain p := exponential_zero_mem g.D g.reg p

lemma base_eq (u : TM) : g.geo u 0 = u.1 :=
  congrArg (fun w : TM => w.1) ((maximalGeodesicFlow g.D g.reg).initial u)

lemma rate_eq {u : TM} (h : t ∈ g.times u) :
    (curveVelocity (I := I₀) (g.geo u) t : E) = (g.phase t u).2 :=
  by
    have H := congrArg (fun w : TM => (w.2 : E)) ((maximalGeodesic_spec g.D g.reg u).2 h)
    exact H

lemma line {u : TM} (h : t ∈ g.times u) :
    t • (u.2 : E) ∈ g.domain u.1 ∧ g.exp u.1 (t • (u.2 : E)) = g.geo u t :=
  exponential_radial g.D g.reg u h

lemma along {u : TM} (h : t ∈ g.times u) :
    (fun s : ℝ => g.exp u.1 (s • (u.2 : E))) =ᶠ[𝓝 t] g.geo u := by
  filter_upwards [(geodesicTimeDomain_open g.D g.reg u).mem_nhds h] with s hs
  exact (g.line hs).2

lemma from_later {u : TM} (hr : r ∈ g.times u) (hs : s ∈ g.times u) :
    g.exp (g.geo u r) ((s-r) • ((g.phase r u).2 : E)) = g.geo u s := by
  let P := maximalGeodesicFlow g.D g.reg
  have ha : (r + (s-r),u) ∈ P.domain := by rw [add_sub_cancel]; exact hs
  have h : s-r ∈ g.times (g.phase r u) := (P.add_domain hr).mpr ha
  refine (g.line h).2.trans ?_
  have he := P.add_value hr h
  rw [add_sub_cancel] at he
  exact congrArg (fun w : TM => w.1) he.symm

lemma normal_eq {p : M} (N : NormalChartAt g.G p) (hd : N.connection = g.D)
    (hv : v ∈ N.exp.source) : g.exp p v = N.exp v := by
  obtain ⟨a,b,ha,hb,γ,hγ,h0,hd0,h1,_⟩ := N.radial_geodesic v hv
  rw [hd] at hγ
  have hz : (0 : ℝ) ∈ Ioo a b := ⟨ha,by linarith⟩
  have he : (1 : ℝ) ∈ Ioo a b := ⟨by linarith,hb⟩
  have hi : tangentLift (E := E) γ 0 = TotalSpace.mk' E p v :=
    TotalSpace.ext h0 (heq_of_eq hd0)
  have hm := maximalGeodesic_maximal g.D g.reg _ isOpen_Ioo ordConnected_Ioo hz hγ hi
  exact (hm.2 he).trans h1

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
