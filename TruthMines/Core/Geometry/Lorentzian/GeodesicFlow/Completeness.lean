module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.CausalEscape

/-! # Geodesic completeness and its genuine incomplete endpoints

Positive affine rescaling shows that future null or timelike
completeness can be tested by existence at unit affine time for
every corresponding native initial vector. Negating this property
produces an actual finite strictly positive maximal endpoint of a
geodesic, not a failure of an auxiliary coordinate chart. In a
strongly causal spacetime the endpoint is accompanied by the
compact escape proved in the preceding geometric modules.
-/

@[expose] public noncomputable section
open Set Filter Bundle Metric
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} (T : TimeOrientation G)

/-- Future null completeness in actual affine parameter time, for
every nonzero future directed null initial vector. -/
def FutureNullGeodesicallyComplete : Prop :=
  ∀ u : TM, G.FutureCausalAt (T.field u.1) u.2 →
    G.form u.1 u.2 u.2 = 0 → u.2 ≠ 0 →
      ∀ t : ℝ, 0 ≤ t → t ∈ geodesicTimeDomain D hreg u

/-- Future timelike completeness in actual affine parameter time. -/
def FutureTimelikeGeodesicallyComplete : Prop :=
  ∀ u : TM, T.FutureTimelikeAt u.1 u.2 →
    ∀ t : ℝ, 0 ≤ t → t ∈ geodesicTimeDomain D hreg u

/-- Future null completeness is precisely existence at unit affine
time for every nonzero genuine future null initial vector. -/
theorem futureNullComplete_iff_exponential :
    FutureNullGeodesicallyComplete D hreg T ↔
    ∀ u : TM, G.FutureCausalAt (T.field u.1) u.2 →
      G.form u.1 u.2 u.2 = 0 → u.2 ≠ 0 → u ∈ exponentialDomain D hreg := by
  constructor
  · exact fun h u c n nz => h u c n nz 1 (by norm_num)
  · intro h u c n nz t ht
    rcases ht.eq_or_lt with eq | p
    · subst t
      exact geodesicTimeDomain_zero D hreg u
    · have n' : G.form u.1 (t • u.2) (t • u.2) = 0 := by
        simp only [map_smul,smul_apply,smul_eq_mul,n,mul_zero]
      have pair : G.form u.1 (T.field u.1) (t • u.2) ≤ 0 := by
        simp only [map_smul,smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos p.le c.2
      have c' : G.FutureCausalAt (T.field (scaleVector t u).1) (scaleVector t u).2 :=
        ⟨n'.le,pair⟩
      exact (exponentialDomain_scale_iff D hreg u t).1
        (h (scaleVector t u) c' n' (smul_ne_zero p.ne' nz))

/-- The corresponding exact criterion for future timelike
geodesic completeness. -/
theorem futureTimelikeComplete_iff_exponential :
    FutureTimelikeGeodesicallyComplete D hreg T ↔
    ∀ u : TM, T.FutureTimelikeAt u.1 u.2 → u ∈ exponentialDomain D hreg := by
  constructor
  · exact fun h u c => h u c 1 (by norm_num)
  · intro h u c t ht
    rcases ht.eq_or_lt with eq | p
    · subst t
      exact geodesicTimeDomain_zero D hreg u
    · exact (exponentialDomain_scale_iff D hreg u t).1
        (h (scaleVector t u) (c.smul_pos p))

/-- A failure of existence at a nonnegative affine time forces a
strictly positive finite maximal future endpoint, which belongs
to the closure but not the genuine maximal interval. -/
theorem exists_finite_future_endpoint (u : TM) {t : ℝ} (ht : 0 ≤ t)
    (missing : t ∉ geodesicTimeDomain D hreg u) :
    ∃ b > (0:ℝ), IsLUB (geodesicTimeDomain D hreg u) b ∧
      b ≤ t ∧ b ∈ closure (geodesicTimeDomain D hreg u) ∧
      b ∉ geodesicTimeDomain D hreg u := by
  let J := geodesicTimeDomain D hreg u
  have hz : 0 ∈ J := geodesicTimeDomain_zero D hreg u
  have ord := geodesicTimeDomain_interval D hreg u
  have oJ := geodesicTimeDomain_open D hreg u
  have bound : t ∈ upperBounds J := by
    intro s hs
    by_contra! gt
    exact missing (ord.out hz hs ⟨ht,gt.le⟩)
  have ne : J.Nonempty := ⟨0,hz⟩
  let b := sSup J
  have lub : IsLUB J b := isLUB_csSup ne ⟨t,bound⟩
  have bp : 0 < b := by
    obtain ⟨δ,δp,inc⟩ := Metric.mem_nhds_iff.1 (oJ.mem_nhds hz)
    have hδ : δ/2 ∈ J := inc (by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0 < δ/2)]
      linarith)
    exact (show 0 < δ/2 by positivity).trans_le (lub.1 hδ)
  have bm : b ∉ J := by
    intro hb
    obtain ⟨δ,δp,inc⟩ := Metric.mem_nhds_iff.1 (oJ.mem_nhds hb)
    have hδ : b+δ/2 ∈ J := inc (by
      rw [mem_ball,Real.dist_eq,show b+δ/2-b=δ/2 by ring,abs_of_pos (by positivity : 0 < δ/2)]
      linarith)
    linarith [lub.1 hδ]
  exact ⟨b,bp,lub,lub.2 bound,lub.mem_closure ne,bm⟩

variable (met : G.toPseudoRiemannianMetric.Compatible D)
include met

/-- Genuine future null incompleteness in a strongly causal spacetime
supplies a nonzero future null maximal geodesic whose finite upper
affine endpoint is not attained. The end eventually escapes every
compact subset of the underlying spacetime. -/
theorem futureNull_incomplete_escapes (strong : T.StronglyCausal)
    (h : ¬ FutureNullGeodesicallyComplete D hreg T) :
    ∃ (u : TM) (b : ℝ), G.FutureCausalAt (T.field u.1) u.2 ∧
      G.form u.1 u.2 u.2 = 0 ∧ u.2 ≠ 0 ∧ 0 < b ∧
      IsLUB (geodesicTimeDomain D hreg u) b ∧
      b ∉ geodesicTimeDomain D hreg u ∧
      ∀ K : Set M, IsCompact K →
        ∀ᶠ t in 𝓝[geodesicTimeDomain D hreg u] b, maximalGeodesic D hreg u t ∉ K := by
  classical
  simp only [FutureNullGeodesicallyComplete,not_forall] at h
  obtain ⟨u,c,n,nz,t,ht,missing⟩ := h
  obtain ⟨b,bp,lub,_,hcl,hb⟩ := exists_finite_future_endpoint D hreg u ht missing
  exact ⟨u,b,c,n,nz,bp,lub,hb,fun _ hK =>
    geodesic_causal_base_escape T D hreg met strong u c nz hcl hb hK⟩

/-- The corresponding true finite escaping affine endpoint of a
future timelike incomplete maximal geodesic. -/
theorem futureTimelike_incomplete_escapes (strong : T.StronglyCausal)
    (h : ¬ FutureTimelikeGeodesicallyComplete D hreg T) :
    ∃ (u : TM) (b : ℝ), T.FutureTimelikeAt u.1 u.2 ∧ 0 < b ∧
      IsLUB (geodesicTimeDomain D hreg u) b ∧
      b ∉ geodesicTimeDomain D hreg u ∧
      ∀ K : Set M, IsCompact K →
        ∀ᶠ t in 𝓝[geodesicTimeDomain D hreg u] b, maximalGeodesic D hreg u t ∉ K := by
  classical
  simp only [FutureTimelikeGeodesicallyComplete,not_forall] at h
  obtain ⟨u,c,t,ht,missing⟩ := h
  obtain ⟨b,bp,lub,_,hcl,hb⟩ := exists_finite_future_endpoint D hreg u ht missing
  exact ⟨u,b,c,bp,lub,hb,fun _ hK =>
    geodesic_causal_base_escape T D hreg met strong u c.causal c.ne_zero hcl hb hK⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
