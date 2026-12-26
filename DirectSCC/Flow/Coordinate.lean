module

public import DirectSCC.Flow.Geometry

/-! # Gauss identities in an arbitrary smooth chart -/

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

open AtlasChart

abbrev mat (c : OpenPartialHomeomorph M E) := metricInChart g.G.toPseudoRiemannianMetric c

abbrev coords (c : OpenPartialHomeomorph M E) (p : M) (v : E) := c (g.exp p v)

variable {c : OpenPartialHomeomorph M E}

omit [T2Space M] in
lemma metric_coord (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (hp : p ∈ c.source)
    (v w : E) :
    g.mat c (c p) (mfderiv I₀ I₀ c p v) (mfderiv I₀ I₀ c p w) = g.G.form p v w := by
  let X : M → E →L[ℝ] E := fun q => mfderiv I₀ I₀ c q
  let A : M → Form E := fun q => g.G.form q
  have hi : (X p).IsInvertible := deriv_invertible c hc hp
  change A (c.symm (c p)) ((X (c.symm (c p))).inverse (X p v))
    ((X (c.symm (c p))).inverse (X p w)) = A p v w
  rw [c.left_inv hp,hi.inverse_apply_self,hi.inverse_apply_self]

omit [T2Space M] in
lemma metric_normal (N : NormalChartAt g.G p) {z : E} (hz : z ∈ N.exp.source) :
    g.mat N.exp.symm z z = g.G.form p z := by
  ext w
  change g.G.form (N.exp z) (field N.exp.symm z (N.exp z))
    (field N.exp.symm w (N.exp z)) = g.G.form p z w
  have he (a : E) : field N.exp.symm a (N.exp z) = mfderiv I₀ I₀ N.exp z a :=
    field_eq_inverse_derivative N.exp.symm N.atlas hz a
  rw [he,he]
  simpa only [one_smul] using N.gauss z hz 1 w

lemma coord_smooth (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (hv : v ∈ g.domain p)
    (hp : g.exp p v ∈ c.source) : ContDiffAt ℝ ∞ (g.coords c p) v :=
  ((contMDiffAt_of_mem_maximalAtlas hc hp).comp v
    (fiberExponential_smoothAt g.D g.reg p hv)).contDiffAt

lemma coord_deriv (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (hv : v ∈ g.domain p)
    (hp : g.exp p v ∈ c.source) (w : E) :
    fderiv ℝ (g.coords c p) v w = mfderiv I₀ I₀ c (g.exp p v) (mfderiv I₀ I₀ (g.exp p) v w) := by
  change fderiv ℝ ((c : M → E) ∘ g.exp p) v w = _
  have h := mfderiv_comp v
    ((contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp))
    ((fiberExponential_smoothAt g.D g.reg p hv).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (fun A => A w) h

lemma coord_gauss (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (hv : v ∈ g.domain p)
    (hp : g.exp p v ∈ c.source) (w : E) :
    rayCov (g.mat c) (g.coords c p) v (fderiv ℝ (g.coords c p) v w) = g.G.form p v w := by
  unfold rayCov
  rw [g.coord_deriv hc hv hp,g.coord_deriv hc hv hp]
  exact (g.metric_coord hc hp _ _).trans
    (global_gauss_lemma g.G.toPseudoRiemannianMetric g.D g.reg g.tor g.met
      (TotalSpace.mk' E p v) hv w)


omit [T2Space M] in
lemma coord_pos (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (hp : p ∈ c.source)
    {a b : E} (ht : g.mat c (c p) a a < 0)
    (ho : g.mat c (c p) a b = 0) (hne : b ≠ 0) : 0 < g.mat c (c p) b b := by
  have hi := deriv_invertible c hc hp
  obtain ⟨x,rfl⟩ := hi.surjective a
  obtain ⟨y,rfl⟩ := hi.surjective b
  rw [g.metric_coord hc hp] at ht ho ⊢
  exact ObserverFrame.positive_perpendicular g.G ht (fun e => hne (by rw [e,map_zero])) ho

lemma coord_kernel (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (hv : v ∈ g.domain p) (hp : g.exp p v ∈ c.source)
    (hn : g.G.form p v v < 0)
    (hk : mfderiv I₀ I₀ (g.exp p) v w = 0) :
    fderiv ℝ (g.coords c p) v w = 0 ∧ ∀ a,
      rayCov (g.mat c) (g.coords c p) v a = 0 → a ≠ 0 →
      0 < g.mat c (g.coords c p v) a a := by
  constructor
  · rw [g.coord_deriv hc hv hp,hk,map_zero]
  intro a ho ha
  exact g.coord_pos hc hp ((g.coord_gauss hc hv hp v).trans_lt hn) ho ha

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
