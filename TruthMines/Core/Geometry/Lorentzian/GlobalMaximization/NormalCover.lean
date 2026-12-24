module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.LocalPairs
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.CutPaths
import Mathlib.Topology.Separation.Regular

/-! # A finite normal cover of a compact causal diamond

Strong causality is expressed by the usual neighborhoods with smaller
endpoint neighborhoods that prevent a causal path from leaving the
larger one. Shrink once more inside these open sets so that even closure
endpoints have the capture property. Compactness supplies a finite
cover; the closures in the compact diamond are the closed vertex domains.
-/

@[expose] public noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} (T : TimeOrientation G)

/-- Strong causality in the usual neighborhood form, using the native
finite piecewise smooth causal path convention. For every neighborhood
there is a smaller open neighborhood such that no causal path between
two points of the smaller one leaves the given neighborhood. -/
def TimeOrientation.StronglyCausal : Prop :=
  ∀ x : M, ∀ W : Set M, IsOpen W → x ∈ W →
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      ∀ {a b : M}, a ∈ V → b ∈ V →
        ∀ P : T.CausalChainWithin univ a b, P.image ⊆ W

namespace GeodesicExponential
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}

/-- One genuine convex normal region with a smaller open neighborhood
whose closure has the strong-causality capture property. -/
structure NormalCell (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (T : TimeOrientation G) where
  normal : ConvexNormalRegion D
  inner : Set M
  isOpen_inner : IsOpen inner
  closure_subset : closure inner ⊆ normal.region
  capture : ∀ {a b : M}, a ∈ closure inner → b ∈ closure inner →
    ∀ P : T.CausalChainWithin univ a b, P.image ⊆ normal.region

namespace NormalCell

variable {T} (C : NormalCell D T)

/-- The compact vertex domain for this cell, inside the fixed compact
causal diamond. -/
def core (K : Set M) : Set M := K ∩ closure C.inner

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem core_subset_region (K : Set M) : C.core K ⊆ C.normal.region :=
  fun _ hx => C.closure_subset hx.2

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem core_compact {K : Set M} (hK : IsCompact K) : IsCompact (C.core K) :=
  hK.inter_right isClosed_closure

variable [T2Space M]

/-- Strong causality gives a normal cell about every point. Both the normal
region and the smaller endpoint region are genuine open manifold sets. -/
theorem exists_cell (strong : T.StronglyCausal)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (x : M) : ∃ C : NormalCell D T, x ∈ C.inner := by
  obtain ⟨c,r,atlas,_,rp,sub,_,hW,_,⟨F⟩⟩ :=
    whitehead_convex_normal_neighborhood D hreg x isOpen_univ (mem_univ x)
  let R : ConvexNormalRegion D := ⟨c,Metric.ball (c x) r,atlas,Metric.isOpen_ball,sub,F⟩
  obtain ⟨V,oV,hV,Vs,capture⟩ := strong x R.region R.isOpen_region hW
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨K,kn,kclosed,ks⟩ := exists_mem_nhds_isClosed_subset (oV.mem_nhds hV)
  let U := interior K
  have k : closure U ⊆ K := closure_minimal interior_subset kclosed
  refine ⟨⟨R,U,isOpen_interior,k.trans (ks.trans Vs),?_⟩,mem_interior_iff_mem_nhds.mpr kn⟩
  intro a b ha hb P
  exact capture (ks (k ha)) (ks (k hb)) P

/-- Every compact set admits a finite cover by such normal cells. -/
theorem finite_cover (strong : T.StronglyCausal)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {K : Set M} (hK : IsCompact K) :
    ∃ S : Finset M, ∃ C : S → NormalCell D T, ∀ x ∈ K, ∃ i : S, x ∈ (C i).inner := by
  classical
  choose C hC using fun x : M => exists_cell (D := D) strong hreg x
  have hcover : K ⊆ ⋃ x : M, (C x).inner := fun x _ => mem_iUnion.mpr ⟨x,hC x⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover (fun x => (C x).inner)
    (fun x => (C x).isOpen_inner) hcover
  refine ⟨S,fun i => C i.1,?_⟩
  intro x hx
  obtain ⟨i,his,hi⟩ := mem_iUnion₂.mp (hS hx)
  exact ⟨⟨i,his⟩,hi⟩

end NormalCell
end GeodesicExponential
end TruthMines.Core.Geometry.Lorentzian
