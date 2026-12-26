module

public import DirectSCC.Flow.Distance
public import DirectSCC.Flow.Corner

/-! # Sigma-compact families of genuine maximizing initial vectors -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

namespace Geometry
variable (g : Geometry E M) {p : M} {v w : E} {s t r : ℝ}

variable {Q : Set M} {a b : ℝ}

def rays (p : M) (Q : Set M) : Set E :=
  {v | g.Optimal (TotalSpace.mk' E p v) ∧ g.exp p v ∈ Q}

def vectors (p : M) (Q : Set M) (a : ℝ) := (fun v : E => a • v) '' g.rays p Q
def slice (p : M) (Q : Set M) (a : ℝ) := g.exp p '' g.vectors p Q a

lemma exp_cont (p : M) : ContinuousOn (g.exp p) (g.domain p) :=
  fun _ hv => (fiberExponential_smoothAt g.D g.reg p hv).continuousAt.continuousWithinAt

lemma rays_domain (p : M) (Q : Set M) : g.rays p Q ⊆ g.domain p := fun _ h => h.1.one

lemma vectors_domain (ha : a ∈ Icc (0:ℝ) 1) :
    g.vectors p Q a ⊆ g.domain p := by
  rintro _ ⟨v,hv,rfl⟩
  exact (g.line (g.opt_times hv.1 ha)).1

lemma slice_eq (h : g.GH) (hp : ∀ q ∈ Q, 0 < g.dist p q) :
    g.exp p '' g.rays p Q = Q := by
  ext q
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hv.2
  · intro hq
    obtain ⟨v,ho,he⟩ := g.exists_optimal h (hp _ hq)
    exact ⟨v,⟨ho,he.symm ▸ hq⟩,he⟩

lemma slice_one (h : g.GH) (hp : ∀ q ∈ Q, 0 < g.dist p q) :
    g.slice p Q 1 = Q := by simpa [slice,vectors] using g.slice_eq h hp

lemma rays_compact (h : g.GH) (p : M) (hq : IsClosed Q) :
    IsSigmaCompact (g.rays p Q) := by
  let A := g.domain p ∩ {v : E | g.T.FutureTimelikeAt p v}
  have ha : IsOpen A := (g.domain_open _).inter (g.T.isOpen_futureTimelikeAt _)
  let : LocallyCompactSpace A := ha.locallyCompactSpace
  let F := fun v : A => g.exp p v
  have hf : Continuous F :=
    continuousOn_iff_continuous_domRestrict.mp ((g.exp_cont p).mono inter_subset_left)
  let R : Form E := g.G.form p
  have hl : Continuous (fun v : A => speed R (v : E)) :=
    (((R.continuous.comp continuous_subtype_val).clm_apply continuous_subtype_val).neg).sqrt
  let C := {v : A | g.dist p (F v) = speed R (v : E)} ∩ F ⁻¹' Q
  have hc : IsClosed C :=
    (isClosed_eq ((g.dist_cont h p).comp hf) hl).inter (hq.preimage hf)
  have hC : IsSigmaCompact C := isSigmaCompact_iff_sigmaCompactSpace.mpr hc.sigmaCompactSpace
  have e : g.rays p Q = (Subtype.val : A → E) '' C := by
    ext v
    constructor
    · intro hv
      exact ⟨⟨v,hv.1.one,hv.1.future⟩,⟨g.optimal_dist h hv.1,hv.2⟩,rfl⟩
    rintro ⟨v,⟨hd,hv⟩,rfl⟩
    refine ⟨⟨v.2.2,v.2.1,?_⟩,hv⟩
    intro P
    exact (g.chain_le_dist h P).trans_eq hd
  rw [e]
  exact hC.image continuous_subtype_val

lemma vectors_compact (h : g.GH) (p : M) (hq : IsClosed Q) (a : ℝ) :
    IsSigmaCompact (g.vectors p Q a) :=
  (g.rays_compact h p hq).image (continuous_const.smul continuous_id)

lemma slice_compact (h : g.GH) (p : M) (hq : IsClosed Q) (ha : a ∈ Icc (0:ℝ) 1) :
    IsSigmaCompact (g.slice p Q a) :=
  (g.vectors_compact h p hq a).image_of_continuousOn
    ((g.exp_cont p).mono (g.vectors_domain ha))

lemma slice_injective (p : M) (Q : Set M) (ha : a ∈ Ioo (0:ℝ) 1) :
    InjOn (g.exp p) (g.vectors p Q a) := by
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ he
  exact g.same_vector hv.1 hw.1 ha ⟨ha.1,ha.2.le⟩ rfl
    ((g.line (g.opt_times hv.1 (Ioo_subset_Icc_self ha))).2.symm.trans
      (he.trans (g.line (g.opt_times hw.1 (Ioo_subset_Icc_self ha))).2))

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
