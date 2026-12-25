module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.CauchyCover
public import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalCompactness
public import TruthMines.Core.Geometry.Lorentzian.MGHD.BoundaryExtension
public import TruthMines.Core.Geometry.Lorentzian.MGHD.ParallelFrame
public import TruthMines.Core.Geometry.Lorentzian.MGHD.GluedManifold
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.Whitehead
public import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.Compactness.Lindelof

/-!
# Direct limit of a nonempty chain of globally hyperbolic vacuum developments

Given a nonempty chain `c : Set (GHDevelopment.{0, uX, uS, uV} a V)` ordered by
Cauchy-fixing time-oriented isometric open embeddings, we construct the direct-limit
manifold `ChainSpace hc_ne hchain`, prove it is Hausdorff, connected, smooth, and
**second-countable** (via a countable rational broken-geodesic basis built from
parallel-transported frames and Whitehead convex normal neighborhoods, requiring no
assumption that `c` is countable), extract a countable cofinal cover by Lindelöfness,
and assemble a `GHDevelopment` upper bound of `c` via `gh_of_cauchy_cover` and
`IsCauchyFixingEmbedding.chronological_iff`.
-/

@[expose] public section
set_option autoImplicit false

open Set Filter Bundle
open scoped Topology Manifold ContDiff BigOperators

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

open GeodesicExponential GeodesicFlow

universe uX uS uV

variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S] [Nonempty S]
  {a : VacuumInitialData X S}
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

/-- Preorder on small globally hyperbolic developments given by Cauchy-fixing embeddings. -/
def devLE (D₁ D₂ : GHDevelopment.{0, uX, uS, uV} a V) : Prop :=
  ∃ ι : D₁.M → D₂.M, IsCauchyFixingEmbedding D₁ D₂ ι

omit [Nonempty S] in
theorem devLE_refl (D : GHDevelopment.{0, uX, uS, uV} a V) : devLE D D :=
  ⟨_root_.id, IsCauchyFixingEmbedding.id D⟩

omit [Nonempty S] in
theorem devLE_trans {D₁ D₂ D₃ : GHDevelopment.{0, uX, uS, uV} a V}
    (h₁₂ : devLE D₁ D₂) (h₂₃ : devLE D₂ D₃) : devLE D₁ D₃ := by
  obtain ⟨ι₁₂, hι₁₂⟩ := h₁₂
  obtain ⟨ι₂₃, hι₂₃⟩ := h₂₃
  exact ⟨ι₂₃ ∘ ι₁₂, hι₁₂.comp hι₂₃⟩

/-- The canonical (unique) Cauchy-fixing embedding witnessing `devLE D₁ D₂`. -/
noncomputable def devEmb {D₁ D₂ : GHDevelopment.{0, uX, uS, uV} a V}
    (h : devLE D₁ D₂) : D₁.M → D₂.M :=
  Classical.choose h

omit [Nonempty S] in
theorem devEmb_spec {D₁ D₂ : GHDevelopment.{0, uX, uS, uV} a V}
    (h : devLE D₁ D₂) : IsCauchyFixingEmbedding D₁ D₂ (devEmb h) :=
  Classical.choose_spec h

theorem devEmb_refl (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (D : GHDevelopment.{0, uX, uS, uV} a V) :
    devEmb (devLE_refl D) = _root_.id :=
  IsCauchyFixingEmbedding.unique hdim (devEmb_spec (devLE_refl D)) (IsCauchyFixingEmbedding.id D)

theorem devEmb_comp (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {D₁ D₂ D₃ : GHDevelopment.{0, uX, uS, uV} a V}
    (h₁₂ : devLE D₁ D₂) (h₂₃ : devLE D₂ D₃) :
    devEmb h₂₃ ∘ devEmb h₁₂ = devEmb (devLE_trans h₁₂ h₂₃) :=
  IsCauchyFixingEmbedding.unique hdim
    ((devEmb_spec h₁₂).comp (devEmb_spec h₂₃)) (devEmb_spec (devLE_trans h₁₂ h₂₃))

theorem devEmb_eq (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {D₁ D₂ : GHDevelopment.{0, uX, uS, uV} a V}
    (h₁ h₂ : devLE D₁ D₂) : devEmb h₁ = devEmb h₂ :=
  IsCauchyFixingEmbedding.unique hdim (devEmb_spec h₁) (devEmb_spec h₂)

omit [Nonempty S] in
/-- Every local isometry preserves the Levi-Civita exponential map and parallel transport. -/
private lemma localIsometry_exponential_eq
    {D₁ D₂ : GHDevelopment.{0, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingEmbedding D₁ D₂ ι)
    (DM₁ : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : D₁.M → Type _))
    (DM₂ : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : D₂.M → Type _))
    (hreg₁ : ∀ U : Set D₁.M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ DM₁.toFun U)
    (hreg₂ : ∀ U : Set D₂.M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ DM₂.toFun U)
    (hcomp₁ : D₁.metric.toPseudoRiemannianMetric.Compatible DM₁) (htor₁ : DM₁.torsion = 0)
    (hcomp₂ : D₂.metric.toPseudoRiemannianMetric.Compatible DM₂) (htor₂ : DM₂.torsion = 0)
    (u : TangentBundle 𝓘(ℝ, V) D₁.M)
    (hu : u ∈ exponentialDomain DM₁ hreg₁) :
    let v : TangentBundle 𝓘(ℝ, V) D₂.M :=
      ⟨ι u.1, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι u.1 u.2⟩
    v ∈ exponentialDomain DM₂ hreg₂ ∧
      ι (exponential DM₁ hreg₁ u) = exponential DM₂ hreg₂ v ∧
      ∀ (i_v : TangentSpace 𝓘(ℝ, V) u.1),
        let γ₁ := maximalGeodesic DM₁ hreg₁ u
        let γ₂ := maximalGeodesic DM₂ hreg₂ v
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι (γ₁ 1)
          (parallelTransport DM₁ hreg₁ γ₁ (geodesicTimeDomain_open DM₁ hreg₁ u)
            (geodesicTimeDomain_interval DM₁ hreg₁ u) ((maximalGeodesic_spec DM₁ hreg₁ u).1.1)
            (geodesicTimeDomain_zero DM₁ hreg₁ u) (t₁ := 1) i_v) =
        parallelTransport DM₂ hreg₂ γ₂ (geodesicTimeDomain_open DM₂ hreg₂ v)
          (geodesicTimeDomain_interval DM₂ hreg₂ v) ((maximalGeodesic_spec DM₂ hreg₂ v).1.1)
          (geodesicTimeDomain_zero DM₂ hreg₂ v) (t₁ := 1)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι u.1 i_v) := by
  intro v
  let e : OpenPartialHomeomorph D₁.M D₂.M := hι.openEmbedding.toOpenPartialHomeomorph ι
  have he_src : e.source = univ := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ hι.openEmbedding
  have he_coe : (e : D₁.M → D₂.M) = ι := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ hι.openEmbedding
  let γ₁ := maximalGeodesic DM₁ hreg₁ u
  let J₁ := geodesicTimeDomain DM₁ hreg₁ u
  have oJ₁ : IsOpen J₁ := geodesicTimeDomain_open DM₁ hreg₁ u
  have ordJ₁ : J₁.OrdConnected := geodesicTimeDomain_interval DM₁ hreg₁ u
  have h0_J₁ : (0 : ℝ) ∈ J₁ := geodesicTimeDomain_zero DM₁ hreg₁ u
  have h1_J₁ : (1 : ℝ) ∈ J₁ := hu
  have hgeo₁ : IsGeodesicOn DM₁ γ₁ J₁ := (maximalGeodesic_spec DM₁ hreg₁ u).1
  have hgeo_push : IsGeodesicOn DM₂ (ι ∘ γ₁) J₁ := by
    rw [← he_coe]
    exact localIsometry_preserves_geodesic hι.isometry DM₁ DM₂ hcomp₁ htor₁ hcomp₂ htor₂
      oJ₁ (fun _ _ => he_src ▸ mem_univ _) hgeo₁
  have hinit_push : tangentLift (E := V) (ι ∘ γ₁) 0 = v := by
    have hinit₁ : tangentLift (E := V) γ₁ 0 = u := maximalGeodesic_initial DM₁ hreg₁ u
    apply TotalSpace.ext
    · change ι (γ₁ 0) = ι u.1
      have h0 : γ₁ 0 = u.1 := by rw [show γ₁ 0 = (tangentLift (E := V) γ₁ 0).1 from rfl, hinit₁]
      exact congrArg ι h0
    · refine heq_of_eq ?_
      have hde := (hι.isometry.1.contMDiffAt (e.open_source.mem_nhds (he_src ▸ mem_univ (γ₁ 0)))).mdifferentiableAt (by simp)
      rw [he_coe] at hde
      have hdγ := (hgeo₁.1.contMDiffAt (oJ₁.mem_nhds h0_J₁)).mdifferentiableAt (by simp)
      have hcmp := mfderiv_comp_apply (0 : ℝ) hde hdγ (1 : ℝ)
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (ι ∘ γ₁) 0 (1 : ℝ) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι u.1 u.2
      rw [hcmp]
      have haux : ∀ (w₁ w₂ : TangentBundle 𝓘(ℝ, V) D₁.M), w₁ = w₂ →
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι w₁.1 w₁.2 = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι w₂.1 w₂.2 := by
        rintro _ _ rfl; rfl
      exact haux (tangentLift (E := V) γ₁ 0) u hinit₁
  have hmax := maximalGeodesic_maximal DM₂ hreg₂ v oJ₁ ordJ₁ h0_J₁ hgeo_push hinit_push
  have hv_dom : v ∈ exponentialDomain DM₂ hreg₂ := hmax.1 h1_J₁
  refine ⟨hv_dom, ?_, fun i_v => ?_⟩
  · change ι (γ₁ 1) = maximalGeodesic DM₂ hreg₂ v 1
    exact (hmax.2 h1_J₁).symm
  · let γ₂ := maximalGeodesic DM₂ hreg₂ v
    let J₂ := geodesicTimeDomain DM₂ hreg₂ v
    have hJ₁_sub : J₁ ⊆ J₂ := hmax.1
    have hEq_J₁ : EqOn (ι ∘ γ₁) γ₂ J₁ := hmax.2.symm
    let V₁ (t : ℝ) : TangentSpace 𝓘(ℝ, V) (γ₁ t) :=
      parallelTransport DM₁ hreg₁ γ₁ oJ₁ ordJ₁ hgeo₁.1 h0_J₁ (t₁ := t) i_v
    have hV₁_par : IsParallelOn DM₁ γ₁ V₁ J₁ :=
      parallelTransport_isParallel DM₁ hreg₁ γ₁ oJ₁ ordJ₁ hgeo₁.1 h0_J₁ i_v
    have hV₁_push : IsParallelOn DM₂ (ι ∘ γ₁)
        (fun t => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι (γ₁ t) (V₁ t)) J₁ := by
      have h := localIsometry_preserves_parallel hι.isometry DM₁ DM₂ hcomp₁ htor₁ hcomp₂ htor₂
        oJ₁ hgeo₁.1 (fun _ _ => he_src ▸ mem_univ _) hV₁_par
      rw [he_coe] at h
      exact h
    let V₂ (t : ℝ) : TangentSpace 𝓘(ℝ, V) (γ₂ t) :=
      parallelTransport DM₂ hreg₂ γ₂ (geodesicTimeDomain_open DM₂ hreg₂ v)
        (geodesicTimeDomain_interval DM₂ hreg₂ v) ((maximalGeodesic_spec DM₂ hreg₂ v).1.1)
        (geodesicTimeDomain_zero DM₂ hreg₂ v) (t₁ := t) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι u.1 i_v)
    have hV₂_par : IsParallelOn DM₂ γ₂ V₂ J₁ := by
      have hfull := parallelTransport_isParallel DM₂ hreg₂ γ₂
        (geodesicTimeDomain_open DM₂ hreg₂ v) (geodesicTimeDomain_interval DM₂ hreg₂ v)
        ((maximalGeodesic_spec DM₂ hreg₂ v).1.1) (geodesicTimeDomain_zero DM₂ hreg₂ v)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι u.1 i_v)
      exact ⟨hfull.1.mono hJ₁_sub, fun t ht => hfull.2 t (hJ₁_sub ht)⟩
    let V₂p (t : ℝ) : TangentSpace 𝓘(ℝ, V) ((ι ∘ γ₁) t) := V₂ t
    have hV₂_on_push : IsParallelOn DM₂ (ι ∘ γ₁) V₂p J₁ := by
      have hsm_out : Jacobi.SmoothOn (ι ∘ γ₁) V₂p J₁ := fun s hs => by
        have h := (hV₂_par.1.contMDiffAt (oJ₁.mem_nhds hs))
        refine (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [oJ₁.mem_nhds hs] with r hr
        exact TotalSpace.ext (hEq_J₁ hr) HEq.rfl
      have hchart := (isParallelOn_iff_chart DM₂ oJ₁ (((maximalGeodesic_spec DM₂ hreg₂ v).1.1).mono hJ₁_sub)
        (hV₂_par.1)).1 hV₂_par
      refine (isParallelOn_iff_chart DM₂ oJ₁ hgeo_push.1 hsm_out).2 fun c hc s hs hsrc => ?_
      have hsrc₂ : γ₂ s ∈ c.source := by rwa [← hEq_J₁ hs]
      have h := hchart c hc s hs hsrc₂
      have hev_γ : (ι ∘ γ₁) =ᶠ[𝓝 s] γ₂ :=
        Filter.mem_of_superset (oJ₁.mem_nhds hs) hEq_J₁
      have hcv : chartVelocity c (ι ∘ γ₁) s = chartVelocity c γ₂ s := by
        unfold chartVelocity curveVelocity
        have hca := (contMDiffAt_of_mem_maximalAtlas hc hsrc).mdifferentiableAt (by simp)
        have hca₂ := (contMDiffAt_of_mem_maximalAtlas hc hsrc₂).mdifferentiableAt (by simp)
        have hga := (hgeo_push.1.contMDiffAt (oJ₁.mem_nhds hs)).mdifferentiableAt (by simp)
        have hga₂ := (((maximalGeodesic_spec DM₂ hreg₂ v).1.1).contMDiffAt
          ((geodesicTimeDomain_open DM₂ hreg₂ v).mem_nhds (hJ₁_sub hs))).mdifferentiableAt (by simp)
        have hm1 : mvfderiv 𝓘(ℝ, V) c ((ι ∘ γ₁) s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (ι ∘ γ₁) s (1 : ℝ)) =
            deriv (c ∘ (ι ∘ γ₁)) s :=
          (mfderiv_comp_apply s hca hga (1 : ℝ)).symm.trans (by rw [mfderiv_eq_fderiv]; rfl)
        have hm2 : mvfderiv 𝓘(ℝ, V) c (γ₂ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ₂ s (1 : ℝ)) =
            deriv (c ∘ γ₂) s :=
          (mfderiv_comp_apply s hca₂ hga₂ (1 : ℝ)).symm.trans (by rw [mfderiv_eq_fderiv]; rfl)
        exact hm1.trans ((hev_γ.fun_comp c).deriv_eq.trans hm2.symm)
      have hcf : chartField c (ι ∘ γ₁) V₂p =ᶠ[𝓝 s]
          chartField c γ₂ V₂ :=
        Filter.mem_of_superset (oJ₁.mem_nhds hs) fun r hr => by
          change mvfderiv 𝓘(ℝ, V) c (ι (γ₁ r)) (V₂ r) =
            mvfderiv 𝓘(ℝ, V) c (γ₂ r) (V₂ r)
          have hr' : ι (γ₁ r) = γ₂ r := hEq_J₁ hr
          have hcg : ∀ {p q : D₂.M}, p = q → ∀ (w : TangentSpace 𝓘(ℝ, V) q),
              mvfderiv 𝓘(ℝ, V) c p w = mvfderiv 𝓘(ℝ, V) c q w := by rintro _ _ rfl _; rfl
          exact hcg hr' (V₂ r)
      have h2 := h.congr_of_eventuallyEq hcf
      rw [hcf.self_of_nhds, hcv]
      have heqs : maximalGeodesic DM₂ hreg₂ v s = ι (γ₁ s) := (hEq_J₁ hs).symm
      rw [heqs] at h2
      exact h2
    have h0_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι (γ₁ 0) (V₁ 0) = V₂p 0 := by
      have h1 : V₁ 0 = i_v := parallelTransport_self DM₁ hreg₁ γ₁ oJ₁ ordJ₁ hgeo₁.1 h0_J₁ i_v
      have h2 : V₂ 0 = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι u.1 i_v :=
        parallelTransport_self DM₂ hreg₂ γ₂ (geodesicTimeDomain_open DM₂ hreg₂ v)
          (geodesicTimeDomain_interval DM₂ hreg₂ v) (maximalGeodesic_spec DM₂ hreg₂ v).1.1
          (geodesicTimeDomain_zero DM₂ hreg₂ v) _
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι (γ₁ 0) (V₁ 0) = V₂ 0
      rw [h1, h2]
      have hproj : γ₁ 0 = u.1 := by rw [show γ₁ 0 = (tangentLift (E := V) γ₁ 0).1 from rfl, maximalGeodesic_initial DM₁ hreg₁ u]
      have haux : ∀ (p₁ p₂ : D₁.M), p₁ = p₂ → ∀ (w : V),
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι p₁ w = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι p₂ w := by
        rintro _ _ rfl _; rfl
      exact haux (γ₁ 0) u.1 hproj i_v
    have huniq := isParallelOn_unique DM₂ hreg₂ oJ₁ ordJ₁ hgeo_push.1 hV₁_push hV₂_on_push h0_J₁ h0_eq 1 h1_J₁
    exact huniq

/-- Preorder on members of a chain ordered by Cauchy-fixing embeddings. -/
@[instance_reducible]
def chainPreorder (c : Set (GHDevelopment.{0, uX, uS, uV} a V)) : Preorder c where
  le D₁ D₂ := devLE D₁.val D₂.val
  le_refl D := devLE_refl D.val
  le_trans _ _ _ := devLE_trans

omit [Nonempty S] in
/-- Directed-order witness for a chain `c` under `chainPreorder`. -/
theorem chainDirectedOrder {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hchain : IsChain devLE c) :
    @IsDirectedOrder c (chainPreorder c).toLE :=
  letI : Preorder c := chainPreorder c
  { directed := fun D₁ D₂ => by
      by_cases heq : D₁.val = D₂.val
      · exact ⟨D₁, devLE_refl D₁.val, by change devLE D₂.val D₁.val; rw [heq]; exact devLE_refl D₂.val⟩
      · rcases hchain D₁.property D₂.property heq with h | h
        · exact ⟨D₂, h, devLE_refl D₂.val⟩
        · exact ⟨D₁, devLE_refl D₁.val, h⟩ }

/-- Canonical transition embedding between members of a chain. -/
noncomputable def chainEmb {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    {D₁ D₂ : c} (h : (chainPreorder c).le D₁ D₂) : D₁.val.M ↪ D₂.val.M :=
  ⟨devEmb h, (devEmb_spec h).openEmbedding.injective⟩

/-- `DirectedSystem` instance on a chain of developments via `devEmb_refl`/`devEmb_comp`. -/
theorem chainDirectedSystem (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (c : Set (GHDevelopment.{0, uX, uS, uV} a V)) :
    @DirectedSystem c (chainPreorder c) (fun D => D.val.M) (fun _ _ h => chainEmb h) :=
  letI : Preorder c := chainPreorder c
  { map_self := fun _ x => congrFun (devEmb_refl hdim _) x
    map_map := fun _ _ _ hij hjk x => congrFun (devEmb_comp hdim hij hjk) x }

/-- Direct-limit setoid on the disjoint union of a chain via Mathlib's `DirectLimit.setoid`. -/
@[instance_reducible]
noncomputable def chainSetoid (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hchain : IsChain devLE c) : Setoid (Σ D : c, D.val.M) :=
  letI : Preorder c := chainPreorder c
  letI : IsDirectedOrder c := chainDirectedOrder hchain
  letI : DirectedSystem (fun D : c => D.val.M) (fun _ _ h => chainEmb h) :=
    chainDirectedSystem hdim c
  DirectLimit.setoid (fun _ _ h => chainEmb h)

/-- The direct-limit spacetime of a chain of small globally hyperbolic developments. -/
def ChainSpace (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hchain : IsChain devLE c) :=
  letI : Preorder c := chainPreorder c
  letI : IsDirectedOrder c := chainDirectedOrder hchain
  letI : DirectedSystem (fun D : c => D.val.M) (fun _ _ h => chainEmb h) :=
    chainDirectedSystem hdim c
  DirectLimit (fun D : c => D.val.M) (fun _ _ h => chainEmb h)

instance chainSpaceTopology (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hchain : IsChain devLE c) : TopologicalSpace (ChainSpace hdim hchain) :=
  inferInstanceAs (TopologicalSpace (Quotient (chainSetoid hdim hchain)))

/-- Canonical inclusion of a member `D ∈ c` into the direct limit. -/
noncomputable def chainIn (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hchain : IsChain devLE c) (D : c) (x : D.val.M) : ChainSpace hdim hchain :=
  Quotient.mk (chainSetoid hdim hchain) ⟨D, x⟩

theorem chainIn_eq_iff (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hchain : IsChain devLE c) (D₁ D₂ : c) (x : D₁.val.M) (y : D₂.val.M) :
    chainIn hdim hchain D₁ x = chainIn hdim hchain D₂ y ↔
      ∃ (D₃ : c) (h₁ : devLE D₁.val D₃.val) (h₂ : devLE D₂.val D₃.val),
        devEmb h₁ x = devEmb h₂ y :=
  Quotient.eq

theorem chainIn_compat (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hchain : IsChain devLE c) {D₁ D₂ : c} (h : devLE D₁.val D₂.val) (x : D₁.val.M) :
    chainIn hdim hchain D₂ (devEmb h x) = chainIn hdim hchain D₁ x := by
  let _ : Preorder c := chainPreorder c
  let _ : IsDirectedOrder c := chainDirectedOrder hchain
  let _ : DirectedSystem (fun D : c => D.val.M) (fun _ _ h => chainEmb h) :=
    chainDirectedSystem hdim c
  exact DirectLimit.mk_apply (F := fun D : c => D.val.M) (f := fun _ _ h => chainEmb h) D₁ D₂ x h

theorem chainIn_injective (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hchain : IsChain devLE c) (D : c) :
    Function.Injective (chainIn hdim hchain D) := by
  let _ : Preorder c := chainPreorder c
  let _ : IsDirectedOrder c := chainDirectedOrder hchain
  let _ : DirectedSystem (fun D : c => D.val.M) (fun _ _ h => chainEmb h) :=
    chainDirectedSystem hdim c
  exact DirectLimit.mk_injective (fun _ _ h => chainEmb h) (fun _ _ h => (chainEmb h).injective) D

theorem chainIn_isOpenEmbedding (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hchain : IsChain devLE c) (D : c) :
    Topology.IsOpenEmbedding (chainIn hdim hchain D) := by
  have hcont : Continuous (chainIn hdim hchain D) :=
    continuous_quotient_mk'.comp (continuous_sigmaMk (i := D))
  classical
  have hopen : IsOpenMap (chainIn hdim hchain D) := fun U hU => by
    show IsOpen ((Quotient.mk (chainSetoid hdim hchain)) ⁻¹' (chainIn hdim hchain D '' U))
    rw [isOpen_sigma_iff]
    intro D'
    have heq_pre : (fun x : D'.val.M => chainIn hdim hchain D' x) ⁻¹' (chainIn hdim hchain D '' U) =
        if h : devLE D.val D'.val then devEmb h '' U
        else if h' : devLE D'.val D.val then devEmb h' ⁻¹' U
        else ∅ := by
      ext y
      by_cases h : devLE D.val D'.val
      · simp only [dite_eq_left h, mem_preimage, mem_image]
        constructor
        · rintro ⟨x, hx, hxy⟩
          have : chainIn hdim hchain D' (devEmb h x) = chainIn hdim hchain D' y :=
            (chainIn_compat hdim hchain h x).trans hxy
          exact ⟨x, hx, chainIn_injective hdim hchain D' this⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, (chainIn_compat hdim hchain h x).symm⟩
      · have h' : devLE D'.val D.val := by
          by_cases heq : D.val = D'.val
          · exfalso; exact h (heq ▸ devLE_refl D.val)
          · exact (hchain D.property D'.property heq).resolve_left h
        simp only [dite_eq_right h, dite_eq_left h', mem_preimage, mem_image]
        constructor
        · rintro ⟨x, hx, hxy⟩
          have : chainIn hdim hchain D (devEmb h' y) = chainIn hdim hchain D x :=
            (chainIn_compat hdim hchain h' y).trans hxy.symm
          have := chainIn_injective hdim hchain D this
          rwa [this]
        · intro hy
          exact ⟨devEmb h' y, hy, chainIn_compat hdim hchain h' y⟩
    change IsOpen ((fun x : D'.val.M => chainIn hdim hchain D' x) ⁻¹' (chainIn hdim hchain D '' U))
    rw [heq_pre]
    split_ifs with h h'
    · exact (devEmb_spec h).openEmbedding.isOpenMap U hU
    · exact hU.preimage (devEmb_spec h').openEmbedding.continuous
    · exact isOpen_empty
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont
    (chainIn_injective hdim hchain D) hopen

theorem chainSpace_t2 (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hchain : IsChain devLE c) : T2Space (ChainSpace hdim hchain) := by
  refine ⟨fun p q hne => ?_⟩
  induction p using Quotient.ind with
  | _ px =>
  induction q using Quotient.ind with
  | _ qy =>
  obtain ⟨D₁, x⟩ := px
  obtain ⟨D₂, y⟩ := qy
  have hdom : ∃ (D₃ : c), devLE D₁.val D₃.val ∧ devLE D₂.val D₃.val := by
    by_cases heq : D₁.val = D₂.val
    · exact ⟨D₂, heq ▸ devLE_refl _, devLE_refl _⟩
    · rcases hchain D₁.property D₂.property heq with h | h
      · exact ⟨D₂, h, devLE_refl _⟩
      · exact ⟨D₁, devLE_refl _, h⟩
  obtain ⟨D₃, h₁, h₂⟩ := hdom
  have hxne : devEmb h₁ x ≠ devEmb h₂ y := fun heq =>
    hne ((chainIn_eq_iff hdim hchain D₁ D₂ x y).2 ⟨D₃, h₁, h₂, heq⟩)
  obtain ⟨U, W, hU, hW, hxU, hyW, hdisj⟩ := t2_separation hxne
  have he := chainIn_isOpenEmbedding hdim hchain D₃
  refine ⟨chainIn hdim hchain D₃ '' U, chainIn hdim hchain D₃ '' W,
    he.isOpenMap U hU, he.isOpenMap W hW, ?_, ?_, ?_⟩
  · change chainIn hdim hchain D₁ x ∈ chainIn hdim hchain D₃ '' U
    rw [← chainIn_compat hdim hchain h₁ x]
    exact mem_image_of_mem _ hxU
  · change chainIn hdim hchain D₂ y ∈ chainIn hdim hchain D₃ '' W
    rw [← chainIn_compat hdim hchain h₂ y]
    exact mem_image_of_mem _ hyW
  · rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, heq⟩
    have := chainIn_injective hdim hchain D₃ heq
    exact Set.disjoint_left.1 hdisj (this ▸ hu) hw

theorem chainSpace_connected (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hc_ne : c.Nonempty) (hchain : IsChain devLE c) :
    ConnectedSpace (ChainSpace hdim hchain) := by
  let D₀ : c := ⟨hc_ne.some, hc_ne.some_mem⟩
  let s₀ : S := Classical.choice ‹Nonempty S›
  let p₀ : ChainSpace hdim hchain := chainIn hdim hchain D₀ (D₀.val.marking.map s₀)
  have hp₀_eq (D : c) : chainIn hdim hchain D (D.val.marking.map s₀) = p₀ := by
    by_cases heq : D.val = D₀.val
    · exact (chainIn_eq_iff hdim hchain D D₀ _ _).2
        ⟨D₀, heq ▸ devLE_refl _, devLE_refl _,
          ((devEmb_spec (heq ▸ devLE_refl _)).fixes_marking s₀).trans
            ((devEmb_spec (devLE_refl _)).fixes_marking s₀).symm⟩
    · rcases hchain D.property D₀.property heq with h | h
      · exact (chainIn_eq_iff hdim hchain D D₀ _ _).2
          ⟨D₀, h, devLE_refl _,
            ((devEmb_spec h).fixes_marking s₀).trans
              ((devEmb_spec (devLE_refl _)).fixes_marking s₀).symm⟩
      · exact (chainIn_eq_iff hdim hchain D D₀ _ _).2
          ⟨D, devLE_refl _, h,
            ((devEmb_spec (devLE_refl _)).fixes_marking s₀).trans
              ((devEmb_spec h).fixes_marking s₀).symm⟩
  have huniv : (⋃ D : c, range (chainIn hdim hchain D)) = univ := by
    ext q; simp only [mem_iUnion, mem_range, mem_univ, iff_true]
    exact ⟨(Quotient.out q).1, (Quotient.out q).2, Quotient.out_eq q⟩
  have hpre : IsPreconnected (⋃ D : c, range (chainIn hdim hchain D)) :=
    isPreconnected_iUnion ⟨p₀, mem_iInter.2 fun D => ⟨D.val.marking.map s₀, hp₀_eq D⟩⟩
      (fun D => isPreconnected_range (chainIn_isOpenEmbedding hdim hchain D).continuous)
  exact { isPreconnected_univ := by rw [← huniv]; exact hpre, toNonempty := ⟨p₀⟩ }

/-- Smooth `ChartedSpace V` atlas on the direct limit induced by the open inclusions. -/
noncomputable abbrev chainChartedSpace (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hchain : IsChain devLE c) : ChartedSpace V (ChainSpace hdim hchain) where
  atlas := ⋃ D : c, (fun ch : OpenPartialHomeomorph D.val.M V =>
    ((chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D)).symm.trans ch) ''
    atlas V D.val.M
  chartAt p :=
    let D : c := (Quotient.out p).1
    let x : D.val.M := (Quotient.out p).2
    ((chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D)).symm.trans (chartAt V x)
  mem_chart_source p := by
    let D : c := (Quotient.out p).1
    let x : D.val.M := (Quotient.out p).2
    have hpx : chainIn hdim hchain D x = p := Quotient.out_eq p
    let e := (chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D)
    have hsymm : e.symm p = x := by
      have : e x = p := (congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) x).trans hpx
      rw [← this]; exact e.left_inv (by simp [e, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source])
    exact ⟨by change p ∈ e.target; rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, ← hpx]; exact mem_range_self x,
      by change e.symm p ∈ (chartAt V x).source; rw [hsymm]; exact mem_chart_source V x⟩
  chart_mem_atlas p := by
    refine mem_iUnion.2 ⟨(Quotient.out p).1, chartAt V (Quotient.out p).2, chart_mem_atlas V _, rfl⟩

/-- Smooth manifold structure (`C^∞`) on the direct limit. -/
theorem chainIsManifold (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hchain : IsChain devLE c) :
    letI := chainChartedSpace hdim hchain
    IsManifold 𝓘(ℝ, V) ∞ (ChainSpace hdim hchain) := by
  let := chainChartedSpace hdim hchain
  have : HasGroupoid (ChainSpace hdim hchain) (contDiffGroupoid ∞ 𝓘(ℝ, V)) := by
    constructor
    rintro _ _ h1 h2
    rcases mem_iUnion.1 h1 with ⟨D₁, c₁, hc₁, rfl⟩
    rcases mem_iUnion.1 h2 with ⟨D₂, c₂, hc₂, rfl⟩
    have hdom : ∃ D₃ : c, devLE D₁.val D₃.val ∧ devLE D₂.val D₃.val := by
      by_cases heq : D₁.val = D₂.val
      · exact ⟨D₂, heq ▸ devLE_refl _, devLE_refl _⟩
      · rcases hchain D₁.property D₂.property heq with h | h
        · exact ⟨D₂, h, devLE_refl _⟩
        · exact ⟨D₁, devLE_refl _, h⟩
    obtain ⟨D₃, h₁₃, h₂₃⟩ := hdom
    let e₁ := (chainIn_isOpenEmbedding hdim hchain D₁).toOpenPartialHomeomorph (chainIn hdim hchain D₁)
    let e₂ := (chainIn_isOpenEmbedding hdim hchain D₂).toOpenPartialHomeomorph (chainIn hdim hchain D₂)
    let f₁ := (devEmb_spec h₁₃).openEmbedding.toOpenPartialHomeomorph (devEmb h₁₃)
    let f₂ := (devEmb_spec h₂₃).openEmbedding.toOpenPartialHomeomorph (devEmb h₂₃)
    let T₁ := e₁.symm.trans c₁
    let T₂ := e₂.symm.trans c₂
    have hsm_f₁ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (f₁ : D₁.val.M → D₃.val.M) f₁.source := (devEmb_spec h₁₃).isometry.1
    have hsm_f₁i : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (f₁.symm : D₃.val.M → D₁.val.M) f₁.target := (devEmb_spec h₁₃).isometry.2.1
    have hsm_f₂ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (f₂ : D₂.val.M → D₃.val.M) f₂.source := (devEmb_spec h₂₃).isometry.1
    have hsm_f₂i : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (f₂.symm : D₃.val.M → D₂.val.M) f₂.target := (devEmb_spec h₂₃).isometry.2.1
    have hfwd : ContDiffOn ℝ ∞ (T₁.symm.trans T₂ : V → V) (T₁.symm.trans T₂).source := by
      intro v hv
      have hv1 : v ∈ c₁.target := hv.1.1
      have hq_in1 : c₁.symm v ∈ e₁.source := hv.1.2
      have hq_in2 : e₁ (c₁.symm v) ∈ e₂.target := hv.2.1
      have hq_c2 : e₂.symm (e₁ (c₁.symm v)) ∈ c₂.source := hv.2.2
      have hmem_f2t : f₁ (c₁.symm v) ∈ f₂.target := by
        obtain ⟨y, hy⟩ : ∃ y, e₂ y = e₁ (c₁.symm v) := by
          rwa [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hq_in2
        have hyeq : chainIn hdim hchain D₃ (devEmb h₂₃ y) = chainIn hdim hchain D₃ (devEmb h₁₃ (c₁.symm v)) := by
          rw [chainIn_compat hdim hchain h₂₃ y, chainIn_compat hdim hchain h₁₃ (c₁.symm v)]
          exact (congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) y).symm.trans
            (hy.trans (congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) _))
        have heqy := chainIn_injective hdim hchain D₃ hyeq
        rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact ⟨y, heqy⟩
      have hev : (T₁.symm.trans T₂ : V → V) =ᶠ[𝓝 v] (c₂ : D₂.val.M → V) ∘ f₂.symm ∘ f₁ ∘ c₁.symm := by
        filter_upwards [(T₁.symm.trans T₂).open_source.mem_nhds hv] with w hw
        have hmem2 : f₁ (c₁.symm w) ∈ f₂.target := by
          have hw2 : e₁ (c₁.symm w) ∈ e₂.target := hw.2.1
          obtain ⟨y, hy⟩ : ∃ y, e₂ y = e₁ (c₁.symm w) := by
            rwa [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hw2
          have hyeq : chainIn hdim hchain D₃ (devEmb h₂₃ y) = chainIn hdim hchain D₃ (devEmb h₁₃ (c₁.symm w)) := by
            rw [chainIn_compat hdim hchain h₂₃ y, chainIn_compat hdim hchain h₁₃ (c₁.symm w)]
            exact (congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) y).symm.trans
              (hy.trans (congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) _))
          rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
          exact ⟨y, chainIn_injective hdim hchain D₃ hyeq⟩
        have hrel : e₂.symm (e₁ (c₁.symm w)) = f₂.symm (f₁ (c₁.symm w)) := by
          have h1 : e₂ (f₂.symm (f₁ (c₁.symm w))) = e₁ (c₁.symm w) := by
            have := f₂.right_inv hmem2
            change chainIn hdim hchain D₂ (f₂.symm (f₁ (c₁.symm w))) = chainIn hdim hchain D₁ (c₁.symm w)
            rw [← chainIn_compat hdim hchain h₂₃, ← chainIn_compat hdim hchain h₁₃]
            exact congrArg (chainIn hdim hchain D₃) this
          rw [← h1]; exact e₂.left_inv (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]; exact mem_univ _)
        exact congrArg c₂ hrel
      have hcmd : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ((c₂ : D₂.val.M → V) ∘ f₂.symm ∘ f₁ ∘ c₁.symm) v := by
        have hrel0 : f₂.symm (f₁ (c₁.symm v)) = e₂.symm (e₁ (c₁.symm v)) := by
          have h1 : e₂ (f₂.symm (f₁ (c₁.symm v))) = e₁ (c₁.symm v) := by
            change chainIn hdim hchain D₂ (f₂.symm (f₁ (c₁.symm v))) = chainIn hdim hchain D₁ (c₁.symm v)
            rw [← chainIn_compat hdim hchain h₂₃, ← chainIn_compat hdim hchain h₁₃]
            exact congrArg (chainIn hdim hchain D₃) (f₂.right_inv hmem_f2t)
          rw [← h1]; exact (e₂.left_inv (x := f₂.symm (f₁ (c₁.symm v))) (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]; exact mem_univ _)).symm
        have h_c1i : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (c₁.symm : V → D₁.val.M) v := contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₁) hv1
        have h_f1 := hsm_f₁.contMDiffAt (f₁.open_source.mem_nhds (by simp [f₁, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source] : c₁.symm v ∈ f₁.source))
        have h_f2i := hsm_f₂i.contMDiffAt (f₂.open_target.mem_nhds hmem_f2t)
        have h_c2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (c₂ : D₂.val.M → V) (f₂.symm (f₁ (c₁.symm v))) := contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₂) (show f₂.symm (f₁ (c₁.symm v)) ∈ c₂.source by rw [hrel0]; exact hq_c2)
        exact h_c2.comp v (h_f2i.comp v (h_f1.comp v h_c1i))
      exact ((contMDiffAt_iff_contDiffAt.1 hcmd).congr_of_eventuallyEq hev).contDiffWithinAt
    have hbwd : ContDiffOn ℝ ∞ (T₂.symm.trans T₁ : V → V) (T₂.symm.trans T₁).source := by
      intro v hv
      have hv2 : v ∈ c₂.target := hv.1.1
      have hq_in1 : e₂ (c₂.symm v) ∈ e₁.target := hv.2.1
      have hq_c1 : e₁.symm (e₂ (c₂.symm v)) ∈ c₁.source := hv.2.2
      have hmem_f1t : f₂ (c₂.symm v) ∈ f₁.target := by
        obtain ⟨y, hy⟩ : ∃ y, e₁ y = e₂ (c₂.symm v) := by
          rwa [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hq_in1
        have hyeq : chainIn hdim hchain D₃ (devEmb h₁₃ y) = chainIn hdim hchain D₃ (devEmb h₂₃ (c₂.symm v)) := by
          rw [chainIn_compat hdim hchain h₁₃ y, chainIn_compat hdim hchain h₂₃ (c₂.symm v)]
          exact (congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) y).symm.trans
            (hy.trans (congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) _))
        rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact ⟨y, chainIn_injective hdim hchain D₃ hyeq⟩
      have hev : (T₂.symm.trans T₁ : V → V) =ᶠ[𝓝 v] (c₁ : D₁.val.M → V) ∘ f₁.symm ∘ f₂ ∘ c₂.symm := by
        filter_upwards [(T₂.symm.trans T₁).open_source.mem_nhds hv] with w hw
        have hmem1 : f₂ (c₂.symm w) ∈ f₁.target := by
          have hw1 : e₂ (c₂.symm w) ∈ e₁.target := hw.2.1
          obtain ⟨y, hy⟩ : ∃ y, e₁ y = e₂ (c₂.symm w) := by
            rwa [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hw1
          have hyeq : chainIn hdim hchain D₃ (devEmb h₁₃ y) = chainIn hdim hchain D₃ (devEmb h₂₃ (c₂.symm w)) := by
            rw [chainIn_compat hdim hchain h₁₃ y, chainIn_compat hdim hchain h₂₃ (c₂.symm w)]
            exact (congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) y).symm.trans
              (hy.trans (congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) _))
          rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
          exact ⟨y, chainIn_injective hdim hchain D₃ hyeq⟩
        have hrel : e₁.symm (e₂ (c₂.symm w)) = f₁.symm (f₂ (c₂.symm w)) := by
          have h1 : e₁ (f₁.symm (f₂ (c₂.symm w))) = e₂ (c₂.symm w) := by
            change chainIn hdim hchain D₁ (f₁.symm (f₂ (c₂.symm w))) = chainIn hdim hchain D₂ (c₂.symm w)
            rw [← chainIn_compat hdim hchain h₁₃, ← chainIn_compat hdim hchain h₂₃]
            exact congrArg (chainIn hdim hchain D₃) (f₁.right_inv hmem1)
          rw [← h1]; exact e₁.left_inv (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]; exact mem_univ _)
        exact congrArg c₁ hrel
      have hcmd : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ((c₁ : D₁.val.M → V) ∘ f₁.symm ∘ f₂ ∘ c₂.symm) v := by
        have hrel0 : f₁.symm (f₂ (c₂.symm v)) = e₁.symm (e₂ (c₂.symm v)) := by
          have h1 : e₁ (f₁.symm (f₂ (c₂.symm v))) = e₂ (c₂.symm v) := by
            change chainIn hdim hchain D₁ (f₁.symm (f₂ (c₂.symm v))) = chainIn hdim hchain D₂ (c₂.symm v)
            rw [← chainIn_compat hdim hchain h₁₃, ← chainIn_compat hdim hchain h₂₃]
            exact congrArg (chainIn hdim hchain D₃) (f₁.right_inv hmem_f1t)
          rw [← h1]; exact (e₁.left_inv (x := f₁.symm (f₂ (c₂.symm v))) (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]; exact mem_univ _)).symm
        have h_c2i : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (c₂.symm : V → D₂.val.M) v := contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₂) hv2
        have h_f2 := hsm_f₂.contMDiffAt (f₂.open_source.mem_nhds (by simp [f₂, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source] : c₂.symm v ∈ f₂.source))
        have h_f1i := hsm_f₁i.contMDiffAt (f₁.open_target.mem_nhds hmem_f1t)
        have h_c1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (c₁ : D₁.val.M → V) (f₁.symm (f₂ (c₂.symm v))) := contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₁) (show f₁.symm (f₂ (c₂.symm v)) ∈ c₁.source by rw [hrel0]; exact hq_c1)
        exact h_c1.comp v (h_f1i.comp v (h_f2.comp v h_c2i))
      exact ((contMDiffAt_iff_contDiffAt.1 hcmd).congr_of_eventuallyEq hev).contDiffWithinAt
    dsimp only
    refine ⟨by simpa only [T₁, T₂, e₁, e₂, contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, preimage_id_eq, inter_univ, range_id, id_eq] using hfwd, ?_⟩
    have hsym_eq : (T₁.symm.trans T₂).symm = T₂.symm.trans T₁ := by
      ext z <;> simp [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    have hbwd' : ContDiffOn ℝ ∞ ((T₁.symm.trans T₂).symm : V → V) (T₁.symm.trans T₂).target := by
      rw [show (T₁.symm.trans T₂).target = (T₁.symm.trans T₂).symm.source from rfl, hsym_eq]
      exact hbwd
    simpa only [T₁, T₂, e₁, e₂, contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, preimage_id_eq, inter_univ, range_id, id_eq] using hbwd'
  exact ⟨⟩
/-- Each canonical inclusion `chainIn D` into the direct limit is `C^∞`. -/
theorem chainIn_contMDiff (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)} (hchain : IsChain devLE c) (D : c) :
    letI := chainChartedSpace hdim hchain
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chainIn hdim hchain D) := by
  let := chainChartedSpace hdim hchain
  have := chainIsManifold hdim hchain
  intro x
  let eD := (chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D)
  let cD := eD.symm.trans (chartAt V x)
  have hcD_mem : cD ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ (ChainSpace hdim hchain) :=
    IsManifold.subset_maximalAtlas (mem_iUnion.2 ⟨D, chartAt V x, chart_mem_atlas V x, rfl⟩)
  have hx_c : x ∈ (chartAt V x).source := mem_chart_source V x
  have hpx_cD : chainIn hdim hchain D x ∈ cD.source := by
    have h1 : eD x = chainIn hdim hchain D x := congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) x
    have h2 : eD.symm (eD x) = x := eD.left_inv (by simp [eD, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source])
    exact ⟨by change chainIn hdim hchain D x ∈ eD.target; rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact mem_range_self x,
      by change eD.symm (chainIn hdim hchain D x) ∈ (chartAt V x).source; rw [← h1, h2]; exact hx_c⟩
  have hsm_cs : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (cD.symm : V → ChainSpace hdim hchain) (chartAt V x x) := by
    have hval : cD (chainIn hdim hchain D x) = chartAt V x x := by
      have h1 : eD x = chainIn hdim hchain D x := congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) x
      change chartAt V x (eD.symm (chainIn hdim hchain D x)) = chartAt V x x
      rw [← h1, eD.left_inv (by simp [eD, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source])]
    rw [← hval]
    exact contMDiffAt_symm_of_mem_maximalAtlas hcD_mem (cD.map_source hpx_cD)
  have hsm_c : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V x : D.val.M → V) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hx_c
  refine (hsm_cs.comp x hsm_c).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt V x).open_source.mem_nhds hx_c] with y hy
  change chainIn hdim hchain D y = eD ((chartAt V x).symm (chartAt V x y))
  rw [(chartAt V x).left_inv hy, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]

/-- The partial inverse of `chainIn D` is `C^∞` on its open range. -/
theorem chainIn_symm_contMDiffOn (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)} (hchain : IsChain devLE c) (D : c) :
    letI := chainChartedSpace hdim hchain
    let eD := (chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D)
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (eD.symm : ChainSpace hdim hchain → D.val.M) eD.target := by
  let := chainChartedSpace hdim hchain
  have := chainIsManifold hdim hchain
  dsimp only
  intro p hp
  let eD := (chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D)
  let x := eD.symm p
  let cD := eD.symm.trans (chartAt V x)
  have hcD_mem : cD ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ (ChainSpace hdim hchain) :=
    IsManifold.subset_maximalAtlas (mem_iUnion.2 ⟨D, chartAt V x, chart_mem_atlas V x, rfl⟩)
  have hp_cD : p ∈ cD.source := ⟨hp, mem_chart_source V x⟩
  have hsm_1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (cD : ChainSpace hdim hchain → V) p :=
    contMDiffAt_of_mem_maximalAtlas hcD_mem hp_cD
  have hsm_2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ((chartAt V x).symm : V → D.val.M) (cD p) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      ((chartAt V x).map_source (mem_chart_source V x))
  refine ((hsm_2.comp p hsm_1).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [cD.open_source.mem_nhds hp_cD] with q hq
  change eD.symm q = (chartAt V x).symm (chartAt V x (eD.symm q))
  exact ((chartAt V x).left_inv hq.2).symm

/-- The differential of `chainIn D` is a bijection at every point of `D`. -/
theorem mfderiv_chainIn_bijective (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)} (hchain : IsChain devLE c)
    (D : c) (x : D.val.M) :
    letI := chainChartedSpace hdim hchain
    Function.Bijective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) x) := by
  let := chainChartedSpace hdim hchain
  have := chainIsManifold hdim hchain
  let eD := (chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D)
  have hsrc : x ∈ eD.source := by simp [eD, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
  have htgt : eD x ∈ eD.target := eD.map_source hsrc
  have hcoe : (eD : D.val.M → ChainSpace hdim hchain) = chainIn hdim hchain D :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
  have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (eD : D.val.M → ChainSpace hdim hchain) x :=
    (hcoe ▸ chainIn_contMDiff hdim hchain D x).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (eD.symm : ChainSpace hdim hchain → D.val.M) (eD x) :=
    ((chainIn_symm_contMDiffOn hdim hchain D).contMDiffAt (eD.open_target.mem_nhds htgt)).mdifferentiableAt (by simp)
  have hL (v : V) : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eD.symm (eD x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eD x v) = v := by
    have h1 := mfderiv_comp_apply x hd2 hd1 v
    have hev : (eD.symm : ChainSpace hdim hchain → D.val.M) ∘ eD =ᶠ[𝓝 x] _root_.id :=
      Filter.mem_of_superset (eD.open_source.mem_nhds hsrc) fun _ hz => eD.left_inv hz
    rw [← h1, congrArg (fun L => L v) (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))), mfderiv_id]; rfl
  have hR (w : V) : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eD x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eD.symm (eD x) w) = w := by
    have h1 := mfderiv_comp_apply (eD x) (by rwa [eD.left_inv hsrc]) hd2 w
    have hev : (eD : D.val.M → ChainSpace hdim hchain) ∘ eD.symm =ᶠ[𝓝 (eD x)] _root_.id :=
      Filter.mem_of_superset (eD.open_target.mem_nhds htgt) fun _ hz => eD.right_inv hz
    have h2 := congrArg (fun L => L w) (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)))
    have hcast : ∀ {a b : D.val.M}, a = b →
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eD a (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eD.symm (eD x) w) =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eD b (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eD.symm (eD x) w) := by
      rintro _ _ rfl; rfl
    exact (hcast (eD.left_inv hsrc).symm).trans (h1.symm.trans (by rw [h2, mfderiv_id]; rfl))
  rw [← hcoe]
  exact ⟨fun u v h => by rw [← hL u, ← hL v, h], fun w => ⟨_, hR w⟩⟩

/-- Every Whitehead segment in a smooth manifold realizes the exponential map from its
initial point with initial velocity equal to the chart inverse differential applied to
the coordinate velocity. -/
private lemma whitehead_segment_exponential
    {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [T2Space M]
    (DM : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ DM.toFun U)
    {ch : OpenPartialHomeomorph M V} (hch : ch ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ M)
    {p₀ : M} {r : ℝ} (hr_tgt : Metric.ball (ch p₀) r ⊆ ch.target)
    (Fw : ConvexNormalFamily DM ch (Metric.ball (ch p₀) r))
    {xz xq : V} (hxz : xz ∈ Metric.ball (ch p₀) r) (hxq : xq ∈ Metric.ball (ch p₀) r) :
    let w : V := (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz)).inverse (Fw.endpoints.symm (xz, xq)).2
    TotalSpace.mk' V (ch.symm xz) w ∈ exponentialDomain DM hreg ∧
      exponential DM hreg (TotalSpace.mk' V (ch.symm xz) w) = ch.symm xq := by
  intro w
  let σ : ℝ → M := fun t => ch.symm (Fw.interpolation (t, (xz, xq)))
  have hseg := Fw.segment xz hxz xq hxq
  have hz_src : ch.symm xz ∈ ch.source := ch.map_target (hr_tgt hxz)
  have hσ0 : σ 0 = ch.symm xz := hseg.2.1
  have hσ1 : σ 1 = ch.symm xq := hseg.2.2.1
  have hcs_sm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (ch.symm : V → M) ch.target :=
    fun y hy => (contMDiffAt_symm_of_mem_maximalAtlas hch hy).contMDiffWithinAt
  have hinv_eq : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz)).inverse =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch.symm : V → M) xz := by
    let A := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz)
    let B := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch.symm : V → M) xz
    have hd_c := (contMDiffAt_of_mem_maximalAtlas hch hz_src).mdifferentiableAt (by simp)
    have hd_s := (hcs_sm.contMDiffAt (ch.open_target.mem_nhds (hr_tgt hxz))).mdifferentiableAt (by simp)
    have hAB : A.comp B = ContinuousLinearMap.id ℝ V := by
      have hev : (ch : M → V) ∘ ch.symm =ᶠ[𝓝 xz] _root_.id :=
        Filter.mem_of_superset (ch.open_target.mem_nhds (hr_tgt hxz)) fun _ h => ch.right_inv h
      have h1 := mfderiv_comp xz (g := (ch : M → V)) (f := ch.symm) hd_c hd_s
      have h2 := (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))).trans (mfderiv_id (I := 𝓘(ℝ, V)))
      rw [h1] at h2
      ext v
      have := congrArg (fun L => L v) h2
      exact this
    have hBA : B.comp A = ContinuousLinearMap.id ℝ V := by
      have hev : (ch.symm : V → M) ∘ ch =ᶠ[𝓝 (ch.symm xz)] _root_.id :=
        Filter.mem_of_superset (ch.open_source.mem_nhds hz_src) fun _ h => ch.left_inv h
      have hd_s' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (ch.symm : V → M) (ch (ch.symm xz)) := by rw [ch.right_inv (hr_tgt hxz)]; exact hd_s
      have h1 := mfderiv_comp (ch.symm xz) (g := (ch.symm : V → M)) (f := ch) hd_s' hd_c
      have h2 := (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))).trans (mfderiv_id (I := 𝓘(ℝ, V)))
      rw [h1] at h2
      ext v
      have := congrArg (fun L => L v) h2
      have hcast : ∀ {q₁ q₂ : V}, q₁ = q₂ →
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch.symm q₁ (A v) : V) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch.symm q₂ (A v) := by
        rintro _ _ rfl; rfl
      exact (hcast (ch.right_inv (hr_tgt hxz)).symm).trans this
    let e : V ≃L[ℝ] V := ContinuousLinearEquiv.equivOfInverse A B
      (fun v => congrArg (fun L => L v) hBA)
      (fun v => congrArg (fun L => L v) hAB)
    exact ContinuousLinearMap.inverse_equiv e
  have hcv0 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz) (curveVelocity (I := 𝓘(ℝ, V)) σ 0) =
      (Fw.endpoints.symm (xz, xq)).2 := by
    have h := hseg.2.2.2.1
    change mvfderiv 𝓘(ℝ, V) ch (σ 0) (curveVelocity (I := 𝓘(ℝ, V)) σ 0) = _ at h
    have hcast : ∀ {a b : M}, a = b →
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch a (curveVelocity (I := 𝓘(ℝ, V)) σ 0) =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch b (curveVelocity (I := 𝓘(ℝ, V)) σ 0) := by
      rintro _ _ rfl; rfl
    exact (hcast hσ0.symm).trans h
  have hvel0 : curveVelocity (I := 𝓘(ℝ, V)) σ 0 = w := by
    change curveVelocity (I := 𝓘(ℝ, V)) σ 0 =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz)).inverse (Fw.endpoints.symm (xz, xq)).2
    rw [hinv_eq, ← hcv0]
    have h1 := mfderiv_comp_apply (ch.symm xz)
      ((contMDiffAt_symm_of_mem_maximalAtlas hch (ch.map_source hz_src)).mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_maximalAtlas hch hz_src).mdifferentiableAt (by simp))
      (curveVelocity (I := 𝓘(ℝ, V)) σ 0)
    have hev : (ch.symm : V → M) ∘ ch =ᶠ[𝓝 (ch.symm xz)] _root_.id :=
      Filter.mem_of_superset (ch.open_source.mem_nhds hz_src) fun _ h => ch.left_inv h
    have hmf := congrArg (fun L => L (curveVelocity (I := 𝓘(ℝ, V)) σ 0))
      (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)))
    have hcast : ∀ {q₁ q₂ : V}, q₁ = q₂ →
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch.symm q₁
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz) (curveVelocity (I := 𝓘(ℝ, V)) σ 0)) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch.symm q₂
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz) (curveVelocity (I := 𝓘(ℝ, V)) σ 0)) := by
      rintro _ _ rfl; rfl
    have hmf' : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ((ch.symm : V → M) ∘ ch) (ch.symm xz) (curveVelocity (I := 𝓘(ℝ, V)) σ 0) =
        curveVelocity (I := 𝓘(ℝ, V)) σ 0 := by
      rw [hmf, mfderiv_id]; rfl
    exact ((hcast (ch.right_inv (hr_tgt hxz)).symm).trans (h1.symm.trans hmf')).symm
  have hmax := maximalGeodesic_maximal DM hreg (TotalSpace.mk' V (ch.symm xz) w)
    isOpen_Ioo ordConnected_Ioo (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2)
    hseg.1 (TotalSpace.ext hσ0 (heq_of_eq hvel0))
  refine ⟨hmax.1 (by norm_num : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2), ?_⟩
  change maximalGeodesic DM hreg (TotalSpace.mk' V (ch.symm xz) w) 1 = ch.symm xq
  exact (hmax.2 (by norm_num : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2)).trans hσ1

/-- Every nonempty chain direct limit is second-countable, via a countable rational
broken-geodesic basis built from parallel-transported frames and Whitehead convex
normal neighborhoods (requiring no countability assumption on `c`). -/
theorem chainSpace_secondCountable (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hc_ne : c.Nonempty) (hchain : IsChain devLE c) :
    SecondCountableTopology (ChainSpace hdim hchain) := by
  classical
  let := chainChartedSpace hdim hchain
  have := chainIsManifold hdim hchain
  have := chainSpace_t2 hdim hchain
  have := chainSpace_connected hdim hc_ne hchain
  have hlc (D : c) :
      ∃ (DM : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : D.val.M → Type _)),
        D.val.metric.toPseudoRiemannianMetric.Compatible DM ∧
        DM.torsion = 0 ∧
        ∀ U : Set D.val.M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ DM.toFun U :=
    let ⟨DM, met, tor⟩ := AtlasConnection.existsCompatibleTorsionFree D.val.metric.toPseudoRiemannianMetric
    ⟨DM, met, tor, D.val.metric.toPseudoRiemannianMetric.compatible_torsionFree_smooth DM met tor⟩
  choose DM hcomp htor hreg using hlc
  have hdom_pair (D₁ D₂ : c) : ∃ D₃ : c, devLE D₁.val D₃.val ∧ devLE D₂.val D₃.val := by
    by_cases heq : D₁.val = D₂.val
    · exact ⟨D₂, heq ▸ devLE_refl _, devLE_refl _⟩
    · rcases hchain D₁.property D₂.property heq with h | h
      · exact ⟨D₂, h, devLE_refl _⟩
      · exact ⟨D₁, devLE_refl _, h⟩
  have hchain_mf (D₁ D₂ : c) (h : devLE D₁.val D₂.val) (x : D₁.val.M) (v : V) :
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D₂) (devEmb h x)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h) x v) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D₁) x v := by
    have hcomp_eq : chainIn hdim hchain D₂ ∘ devEmb h = chainIn hdim hchain D₁ :=
      funext (chainIn_compat hdim hchain h)
    have hd2 := (chainIn_contMDiff hdim hchain D₂ (devEmb h x)).mdifferentiableAt (by simp)
    have hd1 := ((devEmb_spec h).isometry.1.contMDiffAt
      (((devEmb_spec h).openEmbedding.toOpenPartialHomeomorph (devEmb h)).open_source.mem_nhds
        (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source] : x ∈ ((devEmb_spec h).openEmbedding.toOpenPartialHomeomorph (devEmb h)).source))).mdifferentiableAt (by simp)
    have hch := mfderiv_comp_apply x hd2 hd1 v
    rw [hcomp_eq] at hch; exact hch.symm
  let d : ℕ := Module.finrank ℝ V
  let bV : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
  let D₀ : c := ⟨hc_ne.some, hc_ne.some_mem⟩
  let s₀ : S := Classical.choice ‹Nonempty S›
  let p₀D : D₀.val.M := D₀.val.marking.map s₀
  let p₀ : ChainSpace hdim hchain := chainIn hdim hchain D₀ p₀D
  let e₀ (i : Fin d) : TangentSpace 𝓘(ℝ, V) p₀ :=
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D₀) p₀D (bV i)
  let StepState := Σ p : ChainSpace hdim hchain, Fin d → TangentSpace 𝓘(ℝ, V) p
  let stepRel (st : StepState) (q : Fin d → ℚ) (st' : StepState) : Prop :=
    ∃ (D : c) (pD : D.val.M) (eD : Fin d → TangentSpace 𝓘(ℝ, V) pD),
      chainIn hdim hchain D pD = st.1 ∧
      (∀ i, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) pD (eD i) = st.2 i) ∧
      let u : TangentBundle 𝓘(ℝ, V) D.val.M :=
        TotalSpace.mk' V pD (∑ i : Fin d, (q i : ℝ) • eD i)
      u ∈ exponentialDomain (DM D) (hreg D) ∧
      let γ := maximalGeodesic (DM D) (hreg D) u
      st'.1 = chainIn hdim hchain D (γ 1) ∧
      ∀ i, st'.2 i =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) (γ 1)
          (parallelTransport (DM D) (hreg D) γ
            (geodesicTimeDomain_open (DM D) (hreg D) u)
            (geodesicTimeDomain_interval (DM D) (hreg D) u)
            (maximalGeodesic_spec (DM D) (hreg D) u).1.1
            (geodesicTimeDomain_zero (DM D) (hreg D) u) (t₁ := 1) (eD i))
  have hlift_exp (D D₃ : c) (h : devLE D.val D₃.val)
      (pD : D.val.M) (v : V) (hv : TotalSpace.mk' V pD v ∈ exponentialDomain (DM D) (hreg D)) :
      let v₃ := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h) pD v
      TotalSpace.mk' V (devEmb h pD) v₃ ∈ exponentialDomain (DM D₃) (hreg D₃) ∧
      chainIn hdim hchain D (exponential (DM D) (hreg D) (TotalSpace.mk' V pD v)) =
        chainIn hdim hchain D₃ (exponential (DM D₃) (hreg D₃) (TotalSpace.mk' V (devEmb h pD) v₃)) := by
    have hloc := localIsometry_exponential_eq (devEmb_spec h) (DM D) (DM D₃)
      (hreg D) (hreg D₃) (hcomp D) (htor D) (hcomp D₃) (htor D₃) (TotalSpace.mk' V pD v) hv
    exact ⟨hloc.1, (chainIn_compat hdim hchain h _).symm.trans (congrArg (chainIn hdim hchain D₃) hloc.2.1)⟩
  have hstep_uniq {st : StepState} {q : Fin d → ℚ} {s₁ s₂ : StepState}
      (h₁ : stepRel st q s₁) (h₂ : stepRel st q s₂) : s₁ = s₂ := by
    obtain ⟨D₁, p₁, e₁, hp₁, he₁, hu₁, hpt₁, hf₁⟩ := h₁
    obtain ⟨D₂, p₂, e₂, hp₂, he₂, hu₂, hpt₂, hf₂⟩ := h₂
    obtain ⟨D₃, h13, h23⟩ := hdom_pair D₁ D₂
    have hl₁ := localIsometry_exponential_eq (devEmb_spec h13) (DM D₁) (DM D₃)
      (hreg D₁) (hreg D₃) (hcomp D₁) (htor D₁) (hcomp D₃) (htor D₃)
      (TotalSpace.mk' V p₁ (∑ i : Fin d, (q i : ℝ) • e₁ i)) hu₁
    have hl₂ := localIsometry_exponential_eq (devEmb_spec h23) (DM D₂) (DM D₃)
      (hreg D₂) (hreg D₃) (hcomp D₂) (htor D₂) (hcomp D₃) (htor D₃)
      (TotalSpace.mk' V p₂ (∑ i : Fin d, (q i : ℝ) • e₂ i)) hu₂
    have hpeq : devEmb h13 p₁ = devEmb h23 p₂ :=
      chainIn_injective hdim hchain D₃
        (((chainIn_compat hdim hchain h13 p₁).trans hp₁).trans
          (((chainIn_compat hdim hchain h23 p₂).trans hp₂).symm))
    have heeq (i : Fin d) :
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h13) p₁ (e₁ i) =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h23) p₂ (e₂ i) := by
      have hbij := (mfderiv_chainIn_bijective hdim hchain D₃ (devEmb h23 p₂)).1
      have hc : ∀ {a b : D₃.val.M}, a = b → ∀ (v : V),
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D₃) a v =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D₃) b v := by rintro _ _ rfl _; rfl
      exact hbij ((hc hpeq.symm _).trans
        (((hchain_mf D₁ D₃ h13 p₁ (e₁ i)).trans (he₁ i)).trans
          (((hchain_mf D₂ D₃ h23 p₂ (e₂ i)).trans (he₂ i)).symm)))
    have hv_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h13) p₁ (∑ i : Fin d, (q i : ℝ) • e₁ i) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h23) p₂ (∑ i : Fin d, (q i : ℝ) • e₂ i) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]; exact congrArg ((q i : ℝ) • ·) (heeq i)
    have hu_eq : TotalSpace.mk' V (devEmb h13 p₁) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h13) p₁ (∑ i : Fin d, (q i : ℝ) • e₁ i)) =
        TotalSpace.mk' V (devEmb h23 p₂) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h23) p₂ (∑ i : Fin d, (q i : ℝ) • e₂ i)) :=
      TotalSpace.ext hpeq (heq_of_eq hv_eq)
    have h1eq : s₁.1 = s₂.1 := by
      calc s₁.1 = chainIn hdim hchain D₁ (exponential (DM D₁) (hreg D₁) _) := hpt₁
        _ = chainIn hdim hchain D₃ (devEmb h13 (exponential (DM D₁) (hreg D₁) _)) := (chainIn_compat hdim hchain h13 _).symm
        _ = chainIn hdim hchain D₃ (exponential (DM D₃) (hreg D₃) _) := congrArg (chainIn hdim hchain D₃) hl₁.2.1
        _ = chainIn hdim hchain D₃ (exponential (DM D₃) (hreg D₃) (TotalSpace.mk' V (devEmb h23 p₂) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h23) p₂ (∑ i : Fin d, (q i : ℝ) • e₂ i)))) := congrArg (fun u => chainIn hdim hchain D₃ (exponential (DM D₃) (hreg D₃) u)) hu_eq
        _ = chainIn hdim hchain D₃ (devEmb h23 (exponential (DM D₂) (hreg D₂) _)) := congrArg (chainIn hdim hchain D₃) hl₂.2.1.symm
        _ = chainIn hdim hchain D₂ (exponential (DM D₂) (hreg D₂) _) := chainIn_compat hdim hchain h23 _
        _ = s₂.1 := hpt₂.symm
    have h2eq : HEq s₁.2 s₂.2 := by
      refine Function.hfunext rfl fun i _ hi => ?_; cases hi
      have hL := (hf₁ i).trans (hchain_mf D₁ D₃ h13 _ _).symm
      have hR := (hf₂ i).trans (hchain_mf D₂ D₃ h23 _ _).symm
      rw [hL, hR]
      have hcast : ∀ {a₁ a₂ : D₃.val.M} {w₁ : V} {w₂ : V},
          a₁ = a₂ → w₁ = w₂ →
          HEq (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D₃) a₁ w₁)
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D₃) a₂ w₂) := by
        rintro _ _ _ _ rfl rfl; rfl
      have haux : ∀ (u₁ u₂ : TangentBundle 𝓘(ℝ, V) D₃.val.M), u₁ = u₂ →
          ∀ (w₁ w₂ : V), w₁ = w₂ →
          HEq (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D₃) (maximalGeodesic (DM D₃) (hreg D₃) u₁ 1)
                (parallelTransport (DM D₃) (hreg D₃) (maximalGeodesic (DM D₃) (hreg D₃) u₁)
                  (geodesicTimeDomain_open _ _ _) (geodesicTimeDomain_interval _ _ _)
                  (maximalGeodesic_spec _ _ _).1.1 (geodesicTimeDomain_zero _ _ _) (t₁ := 1) w₁))
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D₃) (maximalGeodesic (DM D₃) (hreg D₃) u₂ 1)
                (parallelTransport (DM D₃) (hreg D₃) (maximalGeodesic (DM D₃) (hreg D₃) u₂)
                  (geodesicTimeDomain_open _ _ _) (geodesicTimeDomain_interval _ _ _)
                  (maximalGeodesic_spec _ _ _).1.1 (geodesicTimeDomain_zero _ _ _) (t₁ := 1) w₂)) := by
        rintro _ _ rfl _ _ rfl; rfl
      have hL := hcast hl₁.2.1 (hl₁.2.2 (e₁ i))
      have hR := hcast hl₂.2.1 (hl₂.2.2 (e₂ i))
      exact hL.trans ((haux _ _ hu_eq _ _ (heeq i)).trans hR.symm)
    exact Sigma.ext h1eq h2eq
  let chainState : List (Fin d → ℚ) → Option StepState :=
    List.rec (some ⟨p₀, e₀⟩) fun q _ acc =>
      acc.bind fun st =>
        if h : ∃ st', stepRel st q st' then some (Classical.choose h) else none
  have hchain_some_step {w : List (Fin d → ℚ)} {q : Fin d → ℚ} {st st' : StepState}
      (hw : chainState w = some st) (hs : stepRel st q st') :
      chainState (q :: w) = some st' := by
    change (chainState w).bind _ = some st'
    rw [hw]; dsimp only [Option.bind]
    have hex : ∃ t, stepRel st q t := ⟨st', hs⟩
    rw [dite_eq_left hex]
    exact congrArg some (hstep_uniq (Classical.choose_spec hex) hs)
  have hchain_li (w : List (Fin d → ℚ)) (st : StepState) (hw : chainState w = some st) :
      LinearIndependent ℝ st.2 := by
    induction w generalizing st with
    | nil =>
      have heq : st = ⟨p₀, e₀⟩ := (Option.some.inj hw).symm
      rw [heq]
      exact bV.linearIndependent.map' (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D₀) p₀D).toLinearMap
        (LinearMap.ker_eq_bot.2 (mfderiv_chainIn_bijective hdim hchain D₀ p₀D).1)
    | cons q w ih =>
      change (chainState w).bind _ = some st at hw
      cases hw' : chainState w with
      | none => rw [hw'] at hw; cases hw
      | some st0 =>
        rw [hw'] at hw; dsimp only [Option.bind] at hw
        split_ifs at hw with hex
        have hs : stepRel st0 q st := (Option.some.inj hw).symm ▸ Classical.choose_spec hex
        obtain ⟨D, pD, eD, hpD, heD, huD, _, hfD⟩ := hs
        have hli_eD : LinearIndependent ℝ eD :=
          Fintype.linearIndependent_iff.2 fun g hg => by
            have := congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) pD) hg
            rw [map_sum, map_zero] at this
            have hsum : (∑ i : Fin d, g i • st0.2 i) = 0 := by
              have h0 : (∑ i : Fin d, g i • (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) pD (eD i) : V)) = 0 := by
                have h1 := this; simp_rw [map_smul] at h1; exact h1
              have h1 : (∑ i : Fin d, g i • (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) pD (eD i) : V)) = (∑ i : Fin d, g i • (st0.2 i : V)) :=
                Finset.sum_congr rfl fun i _ => congrArg (g i • ·) (heD i)
              exact h1.symm.trans h0
            exact Fintype.linearIndependent_iff.1 (ih st0 hw') g hsum
        let uD : TangentBundle 𝓘(ℝ, V) D.val.M := TotalSpace.mk' V pD (∑ i : Fin d, (q i : ℝ) • eD i)
        let peq := parallelTransportEquiv (DM D) (hreg D) (maximalGeodesic (DM D) (hreg D) uD)
          (geodesicTimeDomain_open _ _ _) (geodesicTimeDomain_interval _ _ _)
          (maximalGeodesic_spec _ _ _).1.1 (geodesicTimeDomain_zero _ _ _)
          (t₁ := 1) huD
        have hli_pe := hli_eD.map' peq.toLinearMap (LinearMap.ker_eq_bot.2 peq.injective)
        have hli_out := hli_pe.map' (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) _).toLinearMap
          (LinearMap.ker_eq_bot.2 (mfderiv_chainIn_bijective hdim hchain D _).1)
        exact (funext hfD) ▸ hli_out
  -- Helper: lift a state frame at `zD ∈ D` to a basis of `V`.
  have hlift_frame (D : c) (zD : D.val.M) (w : List (Fin d → ℚ)) (st : StepState)
      (hw : chainState w = some st) (hz : chainIn hdim hchain D zD = st.1) :
      ∃ eD : Fin d → TangentSpace 𝓘(ℝ, V) zD,
        (∀ i, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) zD (eD i) = st.2 i) ∧
        LinearIndependent ℝ eD := by
    have hsurj (i : Fin d) : ∃ v : TangentSpace 𝓘(ℝ, V) zD,
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) zD v = (st.2 i : V) :=
      (mfderiv_chainIn_bijective hdim hchain D zD).2 (st.2 i : V)
    choose eD heD using hsurj
    refine ⟨eD, heD, Fintype.linearIndependent_iff.2 fun g hg => ?_⟩
    have := congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) zD) hg
    rw [map_sum, map_zero] at this
    have hsum : (∑ i : Fin d, g i • st.2 i) = 0 := by
      have h0 : (∑ i : Fin d, g i • (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) zD (eD i) : V)) = 0 := by
        have h1 := this; simp_rw [map_smul] at h1; exact h1
      have h1 : (∑ i : Fin d, g i • (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) zD (eD i) : V)) = (∑ i : Fin d, g i • (st.2 i : V)) :=
        Finset.sum_congr rfl fun i _ => congrArg (g i • ·) (heD i)
      exact h1.symm.trans h0
    exact Fintype.linearIndependent_iff.1 (hchain_li w st hw) g hsum
  -- Helper: continuity of `v ↦ TotalSpace.mk' V zD v`.
  have hfiber_cont (D : c) (zD : D.val.M) :
      Continuous (fun v : V => TotalSpace.mk' V (E := TangentSpace 𝓘(ℝ, V)) zD v) := by
    let tr := trivializationAt V (TangentSpace 𝓘(ℝ, V) : D.val.M → Type _) zD
    have hz_b : zD ∈ tr.baseSet := mem_baseSet_trivializationAt _ _ zD
    have heq (v : V) : TotalSpace.mk' V (E := TangentSpace 𝓘(ℝ, V)) zD v =
        tr.toOpenPartialHomeomorph.symm (zD, (tr.continuousLinearMapAt ℝ zD) v) := by
      have hsrc : TotalSpace.mk' V (E := TangentSpace 𝓘(ℝ, V)) zD v ∈ tr.source := tr.mem_source.2 hz_b
      have hfst : (tr (TotalSpace.mk' V (E := TangentSpace 𝓘(ℝ, V)) zD v)).1 = zD := tr.coe_fst hsrc
      rw [← tr.left_inv hsrc]
      exact congrArg tr.toOpenPartialHomeomorph.symm (Prod.ext hfst (by simp [Bundle.Trivialization.continuousLinearMapAt_apply, hz_b]))
    let f_lin : V → D.val.M × V := fun v => (zD, (tr.continuousLinearMapAt ℝ zD) v)
    have hf_c : Continuous f_lin := continuous_const.prodMk (tr.continuousLinearMapAt ℝ zD).continuous
    have hf_t : ∀ v, f_lin v ∈ tr.target := fun v => tr.mem_target.2 hz_b
    exact (tr.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous hf_c hf_t).congr fun v => (heq v).symm
  -- `S_rat` is dense because its closure is open and nonempty.
  let S_rat : Set (ChainSpace hdim hchain) := {y | ∃ w st, chainState w = some st ∧ y = st.1}
  have hcl_open : IsOpen (closure S_rat) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    let D : c := (Quotient.out y).1
    let yD : D.val.M := (Quotient.out y).2
    have hyD_eq : chainIn hdim hchain D yD = y := Quotient.out_eq y
    obtain ⟨ch, r, hch, hy_ch, hr_pos, hr_tgt, hW_open, hy_W, _, hF_ne⟩ :=
      whitehead_convex_normal_neighborhood (DM D) (hreg D) yD isOpen_univ (mem_univ yD)
    obtain ⟨Fw⟩ := hF_ne
    let W := ch.symm '' Metric.ball (ch yD) r
    have hWU_open : IsOpen (chainIn hdim hchain D '' W) :=
      (chainIn_isOpenEmbedding hdim hchain D).isOpenMap W hW_open
    obtain ⟨z, ⟨zD, hzW, hzD_eq⟩, ⟨w, st, hw, hz_eq⟩⟩ :=
      mem_closure_iff.1 hy (chainIn hdim hchain D '' W) hWU_open ⟨yD, hy_W, hyD_eq⟩
    have hzD_st : chainIn hdim hchain D zD = st.1 := hzD_eq.trans hz_eq
    obtain ⟨eD, heD, hli_eD⟩ := hlift_frame D zD w st hw hzD_st
    have : Nonempty (Fin d) := by
      have hd : 0 < d := by
        have hpos : 0 < Module.finrank ℝ (ℝ × X) := Module.finrank_pos_iff.2 ⟨(1, 0), (0, 0), by simp⟩
        omega
      exact ⟨⟨0, hd⟩⟩
    let bD : Module.Basis (Fin d) ℝ V := basisOfLinearIndependentOfCardEqFinrank hli_eD (by simp [d])
    refine Filter.mem_of_superset (hWU_open.mem_nhds ⟨yD, hy_W, hyD_eq⟩) ?_
    rintro _ ⟨qD, hqW, rfl⟩
    rw [mem_closure_iff]
    intro O hO hqO
    obtain ⟨xq, hxq_B, hxq_eq⟩ := hqW
    obtain ⟨xz, hxz_B, hxz_eq⟩ := hzW
    have hwe := whitehead_segment_exponential (DM D) (hreg D) hch hr_tgt Fw hxz_B hxq_B
    let w0 : V := (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz)).inverse (Fw.endpoints.symm (xz, xq)).2
    have hw0_dom : TotalSpace.mk' V zD w0 ∈ exponentialDomain (DM D) (hreg D) := hxz_eq ▸ hwe.1
    have hw0_exp : exponential (DM D) (hreg D) (TotalSpace.mk' V zD w0) = qD := by
      have : exponential (DM D) (hreg D) (TotalSpace.mk' V (ch.symm xz) w0) = ch.symm xq := hwe.2
      rwa [hxz_eq, hxq_eq] at this
    let Uv : Set V := {v | TotalSpace.mk' V zD v ∈ exponentialDomain (DM D) (hreg D) ∧
      chainIn hdim hchain D (exponential (DM D) (hreg D) (TotalSpace.mk' V zD v)) ∈ O}
    have hUv_open : IsOpen Uv := by
      rw [isOpen_iff_mem_nhds]
      intro v ⟨hv_d, hv_o⟩
      have hf_c := (hfiber_cont D zD).continuousAt (x := v)
      have h1 := ((exponentialDomain_open (DM D) (hreg D)).preimage (hfiber_cont D zD)).mem_nhds hv_d
      let : ChartedSpace (V × V) (TangentBundle 𝓘(ℝ, V) D.val.M) := GeodesicFlow.tangentProductCharts
      have h2 : (fun v : V => chainIn hdim hchain D (exponential (DM D) (hreg D) (TotalSpace.mk' V zD v))) ⁻¹' O ∈ 𝓝 v :=
        ((chainIn_isOpenEmbedding hdim hchain D).continuous.continuousAt.comp
          (((exponential_smooth (DM D) (hreg D)).contMDiffAt
            ((exponentialDomain_open (DM D) (hreg D)).mem_nhds hv_d)).continuousAt.comp hf_c)).preimage_mem_nhds
          (hO.mem_nhds hv_o)
      exact Filter.inter_mem h1 h2
    have hlin_c : Continuous (fun α : Fin d → ℝ => ∑ i : Fin d, α i • eD i) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
    have hα0 : (fun i => bD.repr w0 i) ∈ (fun α : Fin d → ℝ => ∑ i : Fin d, α i • eD i) ⁻¹' Uv := by
      show (∑ i : Fin d, bD.repr w0 i • eD i) ∈ Uv
      have hs : ∑ i : Fin d, bD.repr w0 i • eD i = w0 := by
        have hb : ∀ i, bD i = (eD i : V) := fun i => by
          dsimp only [bD]; exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
        have h1 : (∑ i : Fin d, bD.repr w0 i • (eD i : V)) = (∑ i : Fin d, bD.repr w0 i • bD i) :=
          Finset.sum_congr rfl fun i _ => congrArg ((bD.repr w0) i • ·) (hb i).symm
        exact h1.trans (bD.sum_repr (w0 : V))
      rw [hs]; exact ⟨hw0_dom, by rw [hw0_exp]; exact hqO⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 (hUv_open.preimage hlin_c) _ hα0
    have hrat (i : Fin d) : ∃ qi : ℚ, |(qi : ℝ) - bD.repr w0 i| < δ := by
      obtain ⟨qi, h1, h2⟩ := exists_rat_btwn (show bD.repr w0 i - δ < bD.repr w0 i + δ by linarith)
      exact ⟨qi, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    choose qr hqr using hrat
    have hqr_m : (fun i => (qr i : ℝ)) ∈ (fun α : Fin d → ℝ => ∑ i : Fin d, α i • eD i) ⁻¹' Uv :=
      hδ_sub (by rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]; intro i; simpa [Real.dist_eq] using hqr i)
    let uq : TangentBundle 𝓘(ℝ, V) D.val.M := TotalSpace.mk' V zD (∑ i : Fin d, (qr i : ℝ) • eD i)
    let st' : StepState :=
      ⟨chainIn hdim hchain D (exponential (DM D) (hreg D) uq),
        fun i => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) (maximalGeodesic (DM D) (hreg D) uq 1)
          (parallelTransport (DM D) (hreg D) (maximalGeodesic (DM D) (hreg D) uq)
            (geodesicTimeDomain_open _ _ _) (geodesicTimeDomain_interval _ _ _)
            (maximalGeodesic_spec _ _ _).1.1 (geodesicTimeDomain_zero _ _ _) (t₁ := 1) (eD i))⟩
    exact ⟨st'.1, hqr_m.2, qr :: w, st', hchain_some_step hw ⟨D, zD, eD, hzD_st, heD, hqr_m.1, rfl, fun _ => rfl⟩, rfl⟩
  have hS_dense : closure S_rat = univ :=
    (isClopen_iff.1 ⟨isClosed_closure, hcl_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨p₀, subset_closure ⟨[], ⟨p₀, e₀⟩, rfl, rfl⟩⟩)
  -- Countable rational basis using Whitehead endpoint homeomorphisms.
  let stepSet (w : List (Fin d → ℚ)) (u : Fin d → ℚ) (ρ : ℚ) : Set (ChainSpace hdim hchain) :=
    interior {y | ∃ st, chainState w = some st ∧
      ∃ (D : c) (pD : D.val.M) (eD : Fin d → TangentSpace 𝓘(ℝ, V) pD),
        chainIn hdim hchain D pD = st.1 ∧
        (∀ i, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D) pD (eD i) = st.2 i) ∧
        ∃ x : Fin d → ℝ, (∀ i, |x i - (u i : ℝ)| < (ρ : ℝ)) ∧
          TotalSpace.mk' V pD (∑ i : Fin d, x i • eD i) ∈ exponentialDomain (DM D) (hreg D) ∧
          y = chainIn hdim hchain D (exponential (DM D) (hreg D) (TotalSpace.mk' V pD (∑ i : Fin d, x i • eD i)))}
  let B : Set (Set (ChainSpace hdim hchain)) :=
    range fun t : List (Fin d → ℚ) × (Fin d → ℚ) × ℚ => stepSet t.1 t.2.1 t.2.2
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨⟨w, u, ρ⟩, rfl⟩; exact isOpen_interior
    · intro q U hqU oU
      let D : c := (Quotient.out q).1
      let qD : D.val.M := (Quotient.out q).2
      have hqD_eq : chainIn hdim hchain D qD = q := Quotient.out_eq q
      obtain ⟨ch, r, hch, hq_ch, hr_pos, hr_tgt, hW_open, hq_W, hW_sub, hF_ne⟩ :=
        whitehead_convex_normal_neighborhood (DM D) (hreg D) qD
          (oU.preimage (chainIn_isOpenEmbedding hdim hchain D).continuous) (show qD ∈ chainIn hdim hchain D ⁻¹' U by simpa [hqD_eq] using hqU)
      obtain ⟨Fw⟩ := hF_ne
      let W := ch.symm '' Metric.ball (ch qD) r
      have hWU_open : IsOpen (chainIn hdim hchain D '' W) :=
        (chainIn_isOpenEmbedding hdim hchain D).isOpenMap W hW_open
      have hS_hit : (closure S_rat ∩ (chainIn hdim hchain D '' W)).Nonempty := by
        rw [hS_dense, univ_inter]; exact ⟨q, qD, hq_W, hqD_eq⟩
      obtain ⟨_, ⟨zD, hzW, hzD_eq⟩, ⟨w, st, hw, hz_eq⟩⟩ :=
        mem_closure_iff.1 (by rw [hS_dense]; exact mem_univ q) (chainIn hdim hchain D '' W) hWU_open ⟨qD, hq_W, hqD_eq⟩
      obtain ⟨eD, heD, hli_eD⟩ := hlift_frame D zD w st hw (hzD_eq.trans hz_eq)
      have : Nonempty (Fin d) := by
        have hd : 0 < d := by
          have hpos : 0 < Module.finrank ℝ (ℝ × X) := Module.finrank_pos_iff.2 ⟨(1, 0), (0, 0), by simp⟩
          omega
        exact ⟨⟨0, hd⟩⟩
      let bD : Module.Basis (Fin d) ℝ V := basisOfLinearIndependentOfCardEqFinrank hli_eD (by simp [d])
      obtain ⟨xz, hxz_B, hxz_eq⟩ := hzW
      have hxq_B : ch qD ∈ Metric.ball (ch qD) r := Metric.mem_ball_self hr_pos
      have hz_src : zD ∈ ch.source := hxz_eq ▸ ch.map_target (hr_tgt hxz_B)
      have hcs_sm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (ch.symm : V → D.val.M) ch.target :=
        fun y hy => (contMDiffAt_symm_of_mem_maximalAtlas hch hy).contMDiffWithinAt
      have hinv_eq : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz)).inverse =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch.symm : V → D.val.M) xz := by
        let A : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz)
        let B : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch.symm : V → D.val.M) xz
        have hd_c := (contMDiffAt_of_mem_maximalAtlas hch (hxz_eq.symm ▸ hz_src)).mdifferentiableAt (by simp)
        have hd_s := (contMDiffAt_symm_of_mem_maximalAtlas hch (hr_tgt hxz_B)).mdifferentiableAt (by simp)
        have hAB : A.comp B = ContinuousLinearMap.id ℝ V := by
          have hev : (ch : D.val.M → V) ∘ ch.symm =ᶠ[𝓝 xz] _root_.id :=
            Filter.mem_of_superset (ch.open_target.mem_nhds (hr_tgt hxz_B)) fun _ h => ch.right_inv h
          have h1 := mfderiv_comp xz hd_c hd_s
          have h2 := (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))).trans (mfderiv_id (I := 𝓘(ℝ, V)))
          rw [h1] at h2; ext v
          exact congrArg (fun L => L v) h2
        have hBA : B.comp A = ContinuousLinearMap.id ℝ V := by
          have hev : (ch.symm : V → D.val.M) ∘ ch =ᶠ[𝓝 (ch.symm xz)] _root_.id :=
            Filter.mem_of_superset (ch.open_source.mem_nhds (hxz_eq.symm ▸ hz_src)) fun _ h => ch.left_inv h
          have hd_s' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (ch.symm : V → D.val.M) (ch (ch.symm xz)) := by
            rw [ch.right_inv (hr_tgt hxz_B)]; exact hd_s
          have h1 := mfderiv_comp (ch.symm xz) hd_s' hd_c
          have h2 := (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))).trans (mfderiv_id (I := 𝓘(ℝ, V)))
          rw [h1] at h2; ext v
          have hcast : ∀ {q₁ q₂ : V}, q₁ = q₂ →
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch.symm q₁ (A v) : V) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch.symm q₂ (A v) := by
            rintro _ _ rfl; rfl
          exact (hcast (ch.right_inv (hr_tgt hxz_B)).symm).trans (congrArg (fun L => L v) h2)
        let e : V ≃L[ℝ] V :=
          ContinuousLinearEquiv.equivOfInverse A B (fun v => congrArg (fun L => L v) hBA) (fun v => congrArg (fun L => L v) hAB)
        exact ContinuousLinearMap.inverse_equiv e
      let L_inv : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch.symm : V → D.val.M) xz
      let L_fwd : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz)
      let α_of_y (y : V) : Fin d → ℝ := fun i => bD.repr (L_inv (Fw.endpoints.symm (xz, y)).2) i
      let α0 : Fin d → ℝ := α_of_y (ch qD)
      have hΦ_inv (x : Fin d → ℝ) :
          L_inv (L_fwd (∑ i : Fin d, x i • eD i)) = ∑ i : Fin d, x i • eD i := by
        have hd_ch := (contMDiffAt_of_mem_maximalAtlas hch (hxz_eq.symm ▸ hz_src)).mdifferentiableAt (by simp)
        have hd_chs := (contMDiffAt_symm_of_mem_maximalAtlas hch (hr_tgt hxz_B)).mdifferentiableAt (by simp)
        have hd_chs' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) ch.symm (ch (ch.symm xz)) := by
          rw [ch.right_inv (hr_tgt hxz_B)]; exact hd_chs
        have h1 := mfderiv_comp_apply (ch.symm xz) hd_chs' hd_ch (∑ i : Fin d, x i • eD i)
        have hev : (ch.symm : V → D.val.M) ∘ ch =ᶠ[𝓝 (ch.symm xz)] _root_.id :=
          Filter.mem_of_superset (ch.open_source.mem_nhds (hxz_eq.symm ▸ hz_src)) fun _ h => ch.left_inv h
        have hmf := congrArg (fun L => L (∑ i : Fin d, x i • eD i))
          (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)))
        have hcast : ∀ {a b : V}, a = b →
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch.symm a (L_fwd (∑ i, x i • eD i)) =
              mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch.symm b (L_fwd (∑ i, x i • eD i)) := by rintro _ _ rfl; rfl
        have hr := (hcast (ch.right_inv (hr_tgt hxz_B)).symm).trans (h1.symm.trans (hmf.trans (by rw [mfderiv_id])))
        exact hr
      have hfwd_inv (v : V) : L_fwd (L_inv v) = v := by
        have hd_ch := (contMDiffAt_of_mem_maximalAtlas hch (hxz_eq.symm ▸ hz_src)).mdifferentiableAt (by simp)
        have hd_chs := (contMDiffAt_symm_of_mem_maximalAtlas hch (hr_tgt hxz_B)).mdifferentiableAt (by simp)
        have h1 := mfderiv_comp_apply xz hd_ch hd_chs v
        have hev : (ch : D.val.M → V) ∘ ch.symm =ᶠ[𝓝 xz] _root_.id :=
          Filter.mem_of_superset (ch.open_target.mem_nhds (hr_tgt hxz_B)) fun _ h => ch.right_inv h
        have hmf := congrArg (fun L => L v) (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)))
        exact h1.symm.trans (hmf.trans (by rw [mfderiv_id]; rfl))
      let Φ : (Fin d → ℝ) → V × V := fun x => (xz, L_fwd (∑ i : Fin d, x i • eD i))
      have hlin_Φ : Continuous (fun x : Fin d → ℝ => ∑ i : Fin d, x i • eD i) :=
        continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
      have hΦ_c : Continuous Φ := continuous_const.prodMk (L_fwd.continuous.comp hlin_Φ)
      have hα0_src : Φ α0 ∈ Fw.endpoints.source := by
        have hsum : ∑ i : Fin d, α0 i • (eD i : V) = L_inv (Fw.endpoints.symm (xz, ch qD)).2 := by
          have hb : ∀ i, bD i = (eD i : V) := fun i => by
            dsimp only [bD]; exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
          have := bD.sum_repr (L_inv (Fw.endpoints.symm (xz, ch qD)).2)
          simp_rw [hb] at this; exact this
        have hpair : (xz, ch qD) ∈ Fw.endpoints.target := by rw [Fw.target_eq]; exact ⟨hxz_B, hxq_B⟩
        have hΦ0 : Φ α0 = Fw.endpoints.symm (xz, ch qD) := by
          refine Prod.ext ?_ ?_
          · have h1 := Fw.base (Fw.endpoints.symm (xz, ch qD)) (Fw.endpoints.map_target hpair)
            have h2 := congrArg Prod.fst (Fw.endpoints.right_inv hpair)
            exact (h1.symm.trans h2).symm
          · exact (congrArg L_fwd (show (∑ i : Fin d, α0 i • (eD i : V)) = L_inv (Fw.endpoints.symm (xz, ch qD)).2 from hsum)).trans (hfwd_inv _)
        rw [hΦ0]; exact Fw.endpoints.map_target hpair
      have hΦ0_tgt : Fw.endpoints (Φ α0) ∈ Metric.ball (ch qD) r ×ˢ Metric.ball (ch qD) r := by
        rw [← Fw.target_eq]
        exact Fw.endpoints.map_source hα0_src
      have hopen_α : IsOpen {x : Fin d → ℝ | Φ x ∈ Fw.endpoints.source ∧ (Fw.endpoints (Φ x)).2 ∈ Metric.ball (ch qD) r} :=
        isOpen_iff_mem_nhds.2 fun x ⟨hx1, hx2⟩ =>
          Filter.inter_mem
            ((Fw.endpoints.open_source.preimage hΦ_c).mem_nhds hx1)
            ((continuous_snd.continuousAt.comp ((Fw.endpoints.continuousOn.continuousAt
              (Fw.endpoints.open_source.mem_nhds hx1)).comp hΦ_c.continuousAt)).preimage_mem_nhds
              (Metric.isOpen_ball.mem_nhds hx2))
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hopen_α α0 ⟨hα0_src, hΦ0_tgt.2⟩
      obtain ⟨ρ, hρ_pos, hρ_lt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by linarith)
      have hrat_u (i : Fin d) : ∃ ui : ℚ, |α0 i - (ui : ℝ)| < (ρ : ℝ) := by
        obtain ⟨ui, h1, h2⟩ := exists_rat_btwn (show α0 i - (ρ : ℝ) < α0 i + (ρ : ℝ) by linarith)
        exact ⟨ui, abs_lt.2 ⟨by linarith, by linarith⟩⟩
      choose u hu using hrat_u
      have hcube_sub : ∀ x : Fin d → ℝ, (∀ i, |x i - (u i : ℝ)| < (ρ : ℝ)) →
          Φ x ∈ Fw.endpoints.source ∧ (Fw.endpoints (Φ x)).2 ∈ Metric.ball (ch qD) r := fun x hx =>
        hδ_sub (by
          rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
          intro i; rw [Real.dist_eq]
          have htri := abs_sub_le (x i) (u i : ℝ) (α0 i)
          have h1 := hx i; have h2 := hu i
          rw [abs_sub_comm (α0 i) (u i : ℝ)] at h2
          linarith)
      refine ⟨stepSet w u ρ, ⟨⟨w, u, ρ⟩, rfl⟩, ?_, ?_⟩
      · -- `q ∈ stepSet w u ρ`: exhibit an open neighborhood of `q` inside the defining set.
        have hα_cont (i : Fin d) : ContinuousOn (fun y => α_of_y y i) (Metric.ball (ch qD) r) := fun y hy => by
          have hp : (xz, y) ∈ Fw.endpoints.target := by rw [Fw.target_eq]; exact ⟨hxz_B, hy⟩
          have hf1 := (Fw.endpoints.continuousOn_symm.continuousAt (Fw.endpoints.open_target.mem_nhds hp)).comp
            (continuous_const.prodMk continuous_id).continuousAt
          exact ((bD.coord i).continuous_of_finiteDimensional.continuousAt.comp
            (L_inv.continuous.continuousAt.comp (continuous_snd.continuousAt.comp hf1))).continuousWithinAt
        let Yq : Set V := {y ∈ Metric.ball (ch qD) r | ∀ i, |α_of_y y i - (u i : ℝ)| < (ρ : ℝ)}
        have hYq_open : IsOpen Yq := isOpen_iff_mem_nhds.2 fun y ⟨hy1, hy2⟩ =>
          Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy1)
            (Filter.eventually_all.2 fun i =>
              (((hα_cont i).continuousAt (Metric.isOpen_ball.mem_nhds hy1)).sub continuousAt_const).abs.preimage_mem_nhds
                (isOpen_Iio.mem_nhds (hy2 i)))
        let Vq : Set (ChainSpace hdim hchain) := chainIn hdim hchain D '' (ch.symm '' Yq)
        have hVq_open : IsOpen Vq :=
          (chainIn_isOpenEmbedding hdim hchain D).isOpenMap _
            (ch.symm.isOpen_image_of_subset_source hYq_open (fun y hy => hr_tgt hy.1))
        have hq_Vq : q ∈ Vq := ⟨qD, ⟨ch qD, ⟨hxq_B, hu⟩, ch.left_inv hq_ch⟩, hqD_eq⟩
        exact mem_interior.2 ⟨Vq, fun y hy => by
          obtain ⟨yD, ⟨xy, ⟨hxy_B, hxy_cube⟩, rfl⟩, rfl⟩ := hy
          have hwe := whitehead_segment_exponential (DM D) (hreg D) hch hr_tgt Fw hxz_B hxy_B
          refine ⟨st, hw, D, zD, eD, hzD_eq.trans hz_eq, heD, α_of_y xy, hxy_cube, ?_, ?_⟩
          · have hsum : ∑ i : Fin d, α_of_y xy i • (eD i : V) = L_inv (Fw.endpoints.symm (xz, xy)).2 := by
              have hb : ∀ i, bD i = (eD i : V) := fun i => by
                dsimp only [bD]; exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
              have := bD.sum_repr (L_inv (Fw.endpoints.symm (xz, xy)).2)
              simp_rw [hb] at this; exact this
            rw [hsum, show L_inv = (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz)).inverse from hinv_eq.symm]
            exact hxz_eq ▸ hwe.1
          · have hsum : ∑ i : Fin d, α_of_y xy i • (eD i : V) = L_inv (Fw.endpoints.symm (xz, xy)).2 := by
              have hb : ∀ i, bD i = (eD i : V) := fun i => by
                dsimp only [bD]; exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
              have := bD.sum_repr (L_inv (Fw.endpoints.symm (xz, xy)).2)
              simp_rw [hb] at this; exact this
            rw [hsum, show L_inv = (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz)).inverse from hinv_eq.symm]
            exact congrArg (chainIn hdim hchain D) (by rw [← hxz_eq]; exact hwe.2.symm),
          hVq_open, hq_Vq⟩
      · -- `stepSet w u ρ ⊆ U`: every witness lifts to `D₃ = max(D, D')` and agrees with a point of `W`.
        intro y hy
        obtain ⟨st', hst', D', p', e', hp', he', x, hx_cube, hx_dom, rfl⟩ := interior_subset hy
        have hst_eq : st' = st := Option.some.inj (hst'.symm.trans hw)
        subst st'
        obtain ⟨D₃, h13, h23⟩ := hdom_pair D D'
        have hpeq : devEmb h13 zD = devEmb h23 p' :=
          chainIn_injective hdim hchain D₃ (by
            rw [chainIn_compat hdim hchain h13 zD, chainIn_compat hdim hchain h23 p', hzD_eq, hz_eq, hp'])
        have heeq (i : Fin d) :
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h13) zD (eD i) =
              mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h23) p' (e' i) := by
          have hbij := (mfderiv_chainIn_bijective hdim hchain D₃ (devEmb h23 p')).1
          have hc : ∀ {a b : D₃.val.M}, a = b → ∀ (v : V),
              mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D₃) a v =
                mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chainIn hdim hchain D₃) b v := by rintro _ _ rfl _; rfl
          exact hbij ((hc hpeq.symm _).trans
            (((hchain_mf D D₃ h13 zD (eD i)).trans (heD i)).trans
              (((hchain_mf D' D₃ h23 p' (e' i)).trans (he' i)).symm)))
        have hcube_m := hcube_sub x hx_cube
        let xq' := (Fw.endpoints (Φ x)).2
        have hwe := whitehead_segment_exponential (DM D) (hreg D) hch hr_tgt Fw hxz_B hcube_m.2
        have hpt_W : exponential (DM D) (hreg D) (TotalSpace.mk' V zD (∑ i : Fin d, x i • eD i)) ∈ W := by
          have hsym := Fw.endpoints.left_inv hcube_m.1
          have hsnd : (Fw.endpoints.symm (xz, xq')).2 = L_fwd (∑ i : Fin d, x i • eD i) := by
            have hfst_eq : (Fw.endpoints (Φ x)).1 = xz := Fw.base (Φ x) hcube_m.1
            exact congrArg Prod.snd (show Fw.endpoints.symm (xz, xq') = Φ x from by rw [show (xz, xq') = Fw.endpoints (Φ x) from Prod.ext hfst_eq.symm rfl]; exact hsym)
          have hw_eq : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz)).inverse (Fw.endpoints.symm (xz, xq')).2 =
              ∑ i : Fin d, x i • eD i := by
            rw [hinv_eq, hsnd]; exact hΦ_inv x
          have hex := hwe.2; rw [hw_eq, hxz_eq] at hex
          rw [hex]; exact ⟨xq', hcube_m.2, rfl⟩
        have hD_dom : TotalSpace.mk' V zD (∑ i : Fin d, x i • eD i) ∈ exponentialDomain (DM D) (hreg D) := by
          have hsym := Fw.endpoints.left_inv hcube_m.1
          have hfst_eq : (Fw.endpoints (Φ x)).1 = xz := Fw.base (Φ x) hcube_m.1
          have hsnd : (Fw.endpoints.symm (xz, xq')).2 = L_fwd (∑ i : Fin d, x i • eD i) :=
            congrArg Prod.snd (show Fw.endpoints.symm (xz, xq') = Φ x from by rw [show (xz, xq') = Fw.endpoints (Φ x) from Prod.ext hfst_eq.symm rfl]; exact hsym)
          have hw_eq : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (ch.symm xz)).inverse (Fw.endpoints.symm (xz, xq')).2 =
              ∑ i : Fin d, x i • eD i := by
            rw [hinv_eq, hsnd]; exact hΦ_inv x
          have hd := hwe.1; rw [hw_eq, hxz_eq] at hd; exact hd
        have hl1 := hlift_exp D D₃ h13 zD (∑ i : Fin d, x i • eD i) hD_dom
        have hl2 := hlift_exp D' D₃ h23 p' (∑ i : Fin d, x i • e' i) hx_dom
        have hv_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h13) zD (∑ i : Fin d, x i • eD i) =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h23) p' (∑ i : Fin d, x i • e' i) := by
          rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]; exact congrArg ((x i : ℝ) • ·) (heeq i)
        have hu_eq : TotalSpace.mk' V (devEmb h23 p') (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h23) p' (∑ i : Fin d, x i • e' i)) =
            TotalSpace.mk' V (devEmb h13 zD) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb h13) zD (∑ i : Fin d, x i • eD i)) :=
          TotalSpace.ext hpeq.symm (heq_of_eq hv_eq.symm)
        have heq_y : chainIn hdim hchain D' (exponential (DM D') (hreg D') (TotalSpace.mk' V p' (∑ i : Fin d, x i • e' i))) =
            chainIn hdim hchain D (exponential (DM D) (hreg D) (TotalSpace.mk' V zD (∑ i : Fin d, x i • eD i))) :=
          hl2.2.trans ((congrArg (fun u => chainIn hdim hchain D₃ (exponential (DM D₃) (hreg D₃) u)) hu_eq).trans hl1.2.symm)
        rw [heq_y]; exact hW_sub hpt_W
  exact ⟨⟨B, countable_range _, hB_basis.eq_generateFrom⟩⟩

private theorem chainLimit_metric (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hc_ne : c.Nonempty) (hchain : IsChain devLE c) :
    let _ := chainChartedSpace hdim hchain
    have _ := chainIsManifold hdim hchain
    ∃ G : LorentzianMetric 𝓘(ℝ, V) (ChainSpace hdim hchain),
      ∀ D : c, D.val.metric.IsLocalIsometry G
        ((chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D)) := by
  classical
  let := chainChartedSpace hdim hchain
  have := chainIsManifold hdim hchain
  have := chainSpace_t2 hdim hchain
  have := chainSpace_connected hdim hc_ne hchain
  have := chainSpace_secondCountable hdim hc_ne hchain
  -- Common upper bound for any pair in `c`.
  have hdom_pair (D₁ D₂ : c) : ∃ D₃ : c, devLE D₁.val D₃.val ∧ devLE D₂.val D₃.val := by
    by_cases heq : D₁.val = D₂.val
    · exact ⟨D₂, heq ▸ devLE_refl _, devLE_refl _⟩
    · rcases hchain D₁.property D₂.property heq with h | h
      · exact ⟨D₂, h, devLE_refl _⟩
      · exact ⟨D₁, devLE_refl _, h⟩
  let eD (D : c) : OpenPartialHomeomorph D.val.M (ChainSpace hdim hchain) :=
    (chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D)
  have heD_src (D : c) : (eD D).source = univ := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have heD_tgt (D : c) : (eD D).target = range (chainIn hdim hchain D) :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  have heD_coe (D : c) (x : D.val.M) : (eD D) x = chainIn hdim hchain D x :=
    congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) x
  have hsm (D : c) : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (eD D : D.val.M → ChainSpace hdim hchain) (eD D).source :=
    fun x _ => (funext (heD_coe D) ▸ chainIn_contMDiff hdim hchain D x).contMDiffWithinAt
  have hsm_i (D : c) : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ((eD D).symm : ChainSpace hdim hchain → D.val.M) (eD D).target :=
    chainIn_symm_contMDiffOn hdim hchain D
  -- Transition derivative identity on overlapping inclusions.
  have htrans_mf (D₁ D₂ : c) {p : ChainSpace hdim hchain}
      (h₁ : p ∈ range (chainIn hdim hchain D₁)) (h₂ : p ∈ range (chainIn hdim hchain D₂))
      (v w : TangentSpace 𝓘(ℝ, V) p) :
      D₁.val.metric.form ((eD D₁).symm p)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D₁).symm p v)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D₁).symm p w) =
      D₂.val.metric.form ((eD D₂).symm p)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D₂).symm p v)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D₂).symm p w) := by
    obtain ⟨D₃, h13, h23⟩ := hdom_pair D₁ D₂
    have hpull (A : c) (hA : devLE A.val D₃.val) (hpA : p ∈ range (chainIn hdim hchain A)) :
        A.val.metric.form ((eD A).symm p)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD A).symm p v)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD A).symm p w) =
        D₃.val.metric.form ((eD D₃).symm p)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D₃).symm p v)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D₃).symm p w) := by
      have hp3 : p ∈ range (chainIn hdim hchain D₃) := by
        obtain ⟨x, hx⟩ := hpA
        exact ⟨devEmb hA x, (chainIn_compat hdim hchain hA x).trans hx⟩
      have hpt : devEmb hA ((eD A).symm p) = (eD D₃).symm p := by
        apply chainIn_injective hdim hchain D₃
        rw [chainIn_compat hdim hchain hA, ← heD_coe A, ← heD_coe D₃,
            (eD A).right_inv (heD_tgt A ▸ hpA), (eD D₃).right_inv (heD_tgt D₃ ▸ hp3)]
      have hev : ((eD D₃).symm : ChainSpace hdim hchain → D₃.val.M) =ᶠ[𝓝 p]
          (devEmb hA : A.val.M → D₃.val.M) ∘ (eD A).symm := by
        filter_upwards [(eD A).open_target.mem_nhds (heD_tgt A ▸ hpA)] with q hq
        apply chainIn_injective hdim hchain D₃
        change chainIn hdim hchain D₃ ((eD D₃).symm q) = chainIn hdim hchain D₃ (devEmb hA ((eD A).symm q))
        rw [chainIn_compat hdim hchain hA, ← heD_coe A, (eD A).right_inv hq, ← heD_coe D₃]
        have hq3 : q ∈ (eD D₃).target := by
          rw [heD_tgt D₃]; exact ⟨devEmb hA ((eD A).symm q), (chainIn_compat hdim hchain hA _).trans (by rw [← heD_coe A]; exact (eD A).right_inv hq)⟩
        exact (eD D₃).right_inv hq3
      have hmf (u : TangentSpace 𝓘(ℝ, V) p) :
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D₃).symm p u =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb hA) ((eD A).symm p) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD A).symm p u) := by
        have h1 := congrArg (fun L => L u) (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)))
        have hd_f := ((devEmb_spec hA).isometry.1.contMDiffAt
          (((devEmb_spec hA).openEmbedding.toOpenPartialHomeomorph (devEmb hA)).open_source.mem_nhds
            (by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]; exact mem_univ ((eD A).symm p)))).mdifferentiableAt (by simp)
        have hd_i := ((hsm_i A).contMDiffAt ((eD A).open_target.mem_nhds (heD_tgt A ▸ hpA))).mdifferentiableAt (by simp)
        exact h1.trans (mfderiv_comp_apply p hd_f hd_i u)
      have hiso := (devEmb_spec hA).isometry.2.2 ((eD A).symm p) (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source])
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD A).symm p v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD A).symm p w)
      have hcoe_f : (((devEmb_spec hA).openEmbedding.toOpenPartialHomeomorph (devEmb hA) : OpenPartialHomeomorph _ _) : A.val.M → D₃.val.M) = devEmb hA :=
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
      rw [hcoe_f] at hiso
      rw [← hiso, ← hmf v, ← hmf w, hpt]
    exact (hpull D₁ h13 h₁).trans (hpull D₂ h23 h₂).symm
  -- Define the glued Lorentzian metric `G` on `ChainSpace`.
  let Gform (p : ChainSpace hdim hchain) : TangentSpace 𝓘(ℝ, V) p →L[ℝ] TangentSpace 𝓘(ℝ, V) p →L[ℝ] ℝ :=
    let D := (Quotient.out p).1
    let L : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm p
    let B : V →L[ℝ] V →L[ℝ] ℝ := D.val.metric.form ((eD D).symm p)
    ((B.comp L).flip.comp L).flip
  have hG_on (D : c) (p : ChainSpace hdim hchain) (hp : p ∈ range (chainIn hdim hchain D))
      (v w : TangentSpace 𝓘(ℝ, V) p) :
      Gform p v w =
        D.val.metric.form ((eD D).symm p)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm p v)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm p w) := by
    have hD0 : p ∈ range (chainIn hdim hchain (Quotient.out p).1) :=
      ⟨(Quotient.out p).2, Quotient.out_eq p⟩
    exact htrans_mf (Quotient.out p).1 D hD0 hp v w
  have hinv_eD (D : c) (p : ChainSpace hdim hchain) (hp : p ∈ range (chainIn hdim hchain D)) :
      Function.Bijective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm p) := by
    have hs : (eD D).symm p ∈ (eD D).source := heD_src D ▸ mem_univ _
    have ht : p ∈ (eD D).target := heD_tgt D ▸ hp
    have md1 := ((hsm D).contMDiffAt ((eD D).open_source.mem_nhds hs)).mdifferentiableAt (by simp)
    have md2 := ((hsm_i D).contMDiffAt ((eD D).open_target.mem_nhds ht)).mdifferentiableAt (by simp)
    have hR : ((eD D) : D.val.M → ChainSpace hdim hchain) ∘ (eD D).symm =ᶠ[𝓝 p] _root_.id :=
      Filter.mem_of_superset ((eD D).open_target.mem_nhds ht) fun _ hz => (eD D).right_inv hz
    have hL : ((eD D).symm : ChainSpace hdim hchain → D.val.M) ∘ (eD D) =ᶠ[𝓝 ((eD D).symm p)] _root_.id :=
      Filter.mem_of_superset ((eD D).open_source.mem_nhds hs) fun _ hz => (eD D).left_inv hz
    constructor
    · intro u v huv
      have h (w : TangentSpace 𝓘(ℝ, V) p) :
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) ((eD D).symm p) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm p w) = w := by
        rw [← mfderiv_comp_apply p md1 md2 w, hR.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
      rw [← h u, ← h v, huv]
    · intro w
      refine ⟨mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) ((eD D).symm p) w, ?_⟩
      have md2' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm ((eD D) ((eD D).symm p)) := by
        rw [(eD D).right_inv ht]; exact md2
      have h := mfderiv_comp_apply ((eD D).symm p) md2' md1 w
      have hcg : ∀ {a b : ChainSpace hdim hchain}, a = b → ∀ (u : V),
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm a u = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm b u := by
        rintro _ _ rfl _; rfl
      have hL' : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ((eD D).symm ∘ eD D) ((eD D).symm p) w = w := by
        rw [hL.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
      exact (hcg ((eD D).right_inv ht) _).symm.trans (h.symm.trans hL')
  let G : LorentzianMetric 𝓘(ℝ, V) (ChainSpace hdim hchain) :=
    { form := Gform
      symmetric := fun p v w => by
        let D := (Quotient.out p).1
        have hp : p ∈ range (chainIn hdim hchain D) := ⟨(Quotient.out p).2, Quotient.out_eq p⟩
        rw [hG_on D p hp v w, hG_on D p hp w v, D.val.metric.symmetric]
      nondegenerate := fun p v₁ v₂ h => by
        let D := (Quotient.out p).1
        have hp : p ∈ range (chainIn hdim hchain D) := ⟨(Quotient.out p).2, Quotient.out_eq p⟩
        have hbij := hinv_eD D p hp
        apply hbij.1
        apply D.val.metric.nondegenerate ((eD D).symm p)
        ext w; obtain ⟨u, hu⟩ := hbij.2 w
        have h' := congrArg (fun L => L u) h
        rw [hG_on D p hp v₁ u, hG_on D p hp v₂ u, hu] at h'
        exact h'
      smooth_form := AtlasChart.bilinearSection_smooth_of_fields Gform fun ch hch p hp u v => by
        let D := (Quotient.out p).1
        let ch' := (eD D).trans ch
        have hch' : ch' ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ D.val.M :=
          OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn ch'
            (fun z hz => ((contMDiffAt_of_mem_maximalAtlas hch hz.2).comp z ((hsm D).contMDiffAt ((eD D).open_source.mem_nhds hz.1))).contMDiffWithinAt)
            (fun w hw => (((hsm_i D).contMDiffAt ((eD D).open_target.mem_nhds hw.2)).comp w (contMDiffAt_symm_of_mem_maximalAtlas hch hw.1)).contMDiffWithinAt)
        have hpull_f (q : ChainSpace hdim hchain) (hq : q ∈ ch.source) (hqD : q ∈ range (chainIn hdim hchain D)) (w : V) :
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm q (AtlasChart.field ch w q) = AtlasChart.field ch' w ((eD D).symm q) := by
          have hq' : (eD D).symm q ∈ ch'.source := ⟨(eD D).map_target (heD_tgt D ▸ hqD), by simpa [(eD D).right_inv (heD_tgt D ▸ hqD)] using hq⟩
          have hd_e := ((hsm D).contMDiffAt ((eD D).open_source.mem_nhds hq'.1)).mdifferentiableAt (by simp)
          have hd_ei := ((hsm_i D).contMDiffAt ((eD D).open_target.mem_nhds (heD_tgt D ▸ hqD))).mdifferentiableAt (by simp)
          have hd_c := (contMDiffAt_of_mem_maximalAtlas hch hq).mdifferentiableAt (by simp)
          have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch' ((eD D).symm q) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm q (AtlasChart.field ch w q)) = w := by
            have hc1 := mfderiv_comp_apply ((eD D).symm q) (by simpa [(eD D).right_inv (heD_tgt D ▸ hqD)] using hd_c) hd_e
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm q (AtlasChart.field ch w q))
            have hR : ((eD D) : D.val.M → ChainSpace hdim hchain) ∘ (eD D).symm =ᶠ[𝓝 q] _root_.id :=
              Filter.mem_of_superset ((eD D).open_target.mem_nhds (heD_tgt D ▸ hqD)) fun _ hz => (eD D).right_inv hz
            have h2 := mfderiv_comp_apply q (by simpa [(eD D).right_inv (heD_tgt D ▸ hqD)] using hd_e) hd_ei (AtlasChart.field ch w q)
            have hid : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) ((eD D).symm q) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm q (AtlasChart.field ch w q)) =
                AtlasChart.field ch w q := by
              rw [← h2, hR.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
            change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ((ch : ChainSpace hdim hchain → V) ∘ (eD D)) ((eD D).symm q) _ = w
            rw [hc1, hid]
            have hcg : ∀ {a b : ChainSpace hdim hchain}, a = b →
                (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch a (AtlasChart.field ch w q) : V) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch b (AtlasChart.field ch w q) := by
              rintro _ _ rfl; rfl
            exact (hcg ((eD D).right_inv (heD_tgt D ▸ hqD))).trans (AtlasChart.push_field ch hch w hq)
          have hbij := AtlasChart.deriv_invertible ch' hch' hq'
          apply hbij.injective
          rw [h1, AtlasChart.push_field ch' hch' w hq']
        have hpD : p ∈ range (chainIn hdim hchain D) := ⟨(Quotient.out p).2, Quotient.out_eq p⟩
        have hp' : (eD D).symm p ∈ ch'.source := ⟨(eD D).map_target (heD_tgt D ▸ hpD), by simpa [(eD D).right_inv (heD_tgt D ▸ hpD)] using hp⟩
        have hcomp := (AtlasChart.metricField_smooth D.val.metric.toPseudoRiemannianMetric ch' hch' hp' u v).comp p
          ((hsm_i D).contMDiffAt ((eD D).open_target.mem_nhds (heD_tgt D ▸ hpD)))
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [Filter.inter_mem (ch.open_source.mem_nhds hp) ((eD D).open_target.mem_nhds (heD_tgt D ▸ hpD))] with q ⟨hq, hqD⟩
        change Gform q (AtlasChart.field ch u q) (AtlasChart.field ch v q) =
          D.val.metric.form ((eD D).symm q) (AtlasChart.field ch' u ((eD D).symm q)) (AtlasChart.field ch' v ((eD D).symm q))
        rw [hG_on D q (heD_tgt D ▸ hqD), hpull_f q hq (heD_tgt D ▸ hqD) u, hpull_f q hq (heD_tgt D ▸ hqD) v]
      index_one := fun p => by
        let D := (Quotient.out p).1
        have hp : p ∈ range (chainIn hdim hchain D) := ⟨(Quotient.out p).2, Quotient.out_eq p⟩
        obtain ⟨t₀, ht₀, hpos⟩ := D.val.metric.index_one ((eD D).symm p)
        have hbij := hinv_eD D p hp
        obtain ⟨t, ht⟩ := hbij.2 t₀
        exact ⟨t, by rw [hG_on D p hp, ht, ht₀], fun u hu hne => by
          rw [hG_on D p hp]
          exact hpos _ (by rwa [hG_on D p hp, ht] at hu) (fun hz => hne (hbij.1 (hz.trans (map_zero _).symm)))⟩ }
  -- Local isometries `eD D : D → ChainSpace`.
  have hiso (D : c) : D.val.metric.IsLocalIsometry G (eD D) := by
    refine ⟨hsm D, hsm_i D, fun x _ v w => ?_⟩
    have hp : eD D x ∈ range (chainIn hdim hchain D) := by rw [heD_coe]; exact mem_range_self x
    change Gform (eD D x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) x v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) x w) = D.val.metric.form x v w
    rw [hG_on D (eD D x) hp]
    have hL : ((eD D).symm : ChainSpace hdim hchain → D.val.M) ∘ (eD D) =ᶠ[𝓝 x] _root_.id :=
      Filter.mem_of_superset ((eD D).open_source.mem_nhds (heD_src D ▸ mem_univ x)) fun _ hz => (eD D).left_inv hz
    have hmf (u : V) : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D).symm (eD D x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) x u) = u := by
      have hd1 := ((hsm D).contMDiffAt ((eD D).open_source.mem_nhds (heD_src D ▸ mem_univ x))).mdifferentiableAt (by simp)
      have hd2 := ((hsm_i D).contMDiffAt ((eD D).open_target.mem_nhds ((eD D).map_source (heD_src D ▸ mem_univ x)))).mdifferentiableAt (by simp)
      rw [← mfderiv_comp_apply x hd2 hd1 u, hL.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)), mfderiv_id]; rfl
    rw [hmf v, hmf w, (eD D).left_inv (heD_src D ▸ mem_univ x)]
  exact ⟨G, hiso⟩

private theorem chainLimit_orient (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hc_ne : c.Nonempty) (hchain : IsChain devLE c)
    (G : let _ := chainChartedSpace hdim hchain; have _ := chainIsManifold hdim hchain;
         LorentzianMetric 𝓘(ℝ, V) (ChainSpace hdim hchain))
    (hiso : let _ := chainChartedSpace hdim hchain; have _ := chainIsManifold hdim hchain;
            ∀ D : c, D.val.metric.IsLocalIsometry G
              ((chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D))) :
    let _ := chainChartedSpace hdim hchain
    have _ := chainIsManifold hdim hchain
    ∃ T : TimeOrientation G,
      ∀ D : c, D.val.orient.Preserves T
        ((chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D)) := by
  classical
  let := chainChartedSpace hdim hchain
  have := chainIsManifold hdim hchain
  have := chainSpace_t2 hdim hchain
  have := chainSpace_connected hdim hc_ne hchain
  have := chainSpace_secondCountable hdim hc_ne hchain
  have hdom_pair (D₁ D₂ : c) : ∃ D₃ : c, devLE D₁.val D₃.val ∧ devLE D₂.val D₃.val := by
    by_cases heq : D₁.val = D₂.val
    · exact ⟨D₂, heq ▸ devLE_refl _, devLE_refl _⟩
    · rcases hchain D₁.property D₂.property heq with h | h
      · exact ⟨D₂, h, devLE_refl _⟩
      · exact ⟨D₁, devLE_refl _, h⟩
  let eD (D : c) : OpenPartialHomeomorph D.val.M (ChainSpace hdim hchain) :=
    (chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D)
  have heD_src (D : c) : (eD D).source = univ := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have heD_tgt (D : c) : (eD D).target = range (chainIn hdim hchain D) :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  have heD_coe (D : c) (x : D.val.M) : (eD D) x = chainIn hdim hchain D x :=
    congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) x
  have hsm (D : c) : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (eD D : D.val.M → ChainSpace hdim hchain) (eD D).source :=
    fun x _ => (funext (heD_coe D) ▸ chainIn_contMDiff hdim hchain D x).contMDiffWithinAt
  have hsm_i (D : c) : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ((eD D).symm : ChainSpace hdim hchain → D.val.M) (eD D).target :=
    chainIn_symm_contMDiffOn hdim hchain D
  -- Global smooth time orientation via convex smooth section selection.
  let fD (D : c) (p : ChainSpace hdim hchain) : TangentSpace 𝓘(ℝ, V) p :=
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) ((eD D).symm p) (D.val.orient.field ((eD D).symm p))
  have hfD_tl (D : c) (p : ChainSpace hdim hchain) (hp : p ∈ range (chainIn hdim hchain D)) :
      G.form p (fD D p) (fD D p) < 0 := by
    have h := (hiso D).2.2 ((eD D).symm p) (heD_src D ▸ mem_univ _)
      (D.val.orient.field ((eD D).symm p)) (D.val.orient.field ((eD D).symm p))
    rw [(eD D).right_inv (heD_tgt D ▸ hp)] at h
    exact h.trans_lt (D.val.orient.timelike _)
  have hfD_compat (D₁ D₂ : c) (p : ChainSpace hdim hchain)
      (h₁ : p ∈ range (chainIn hdim hchain D₁)) (h₂ : p ∈ range (chainIn hdim hchain D₂)) :
      G.form p (fD D₁ p) (fD D₂ p) < 0 := by
    obtain ⟨D₃, h13, h23⟩ := hdom_pair D₁ D₂
    have h3 : p ∈ range (chainIn hdim hchain D₃) := by
      obtain ⟨x, hx⟩ := h₁; exact ⟨devEmb h13 x, (chainIn_compat hdim hchain h13 x).trans hx⟩
    have hf_push (A : c) (hA : devLE A.val D₃.val) (hpA : p ∈ range (chainIn hdim hchain A)) :
        G.form p (fD A p) (fD D₃ p) < 0 := by
      have hp_eq : devEmb hA ((eD A).symm p) = (eD D₃).symm p := by
        apply chainIn_injective hdim hchain D₃
        rw [chainIn_compat hdim hchain hA, ← heD_coe A, ← heD_coe D₃,
            (eD A).right_inv (heD_tgt A ▸ hpA), (eD D₃).right_inv (heD_tgt D₃ ▸ h3)]

      have hchain_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D₃) (devEmb hA ((eD A).symm p))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb hA) ((eD A).symm p) (A.val.orient.field ((eD A).symm p))) =
          fD A p := by
        have hce : (eD D₃ : D₃.val.M → ChainSpace hdim hchain) ∘ devEmb hA = eD A :=
          funext fun x => (heD_coe D₃ _).trans ((chainIn_compat hdim hchain hA x).trans (heD_coe A x).symm)
        have hd3 := ((hsm D₃).contMDiffAt ((eD D₃).open_source.mem_nhds (heD_src D₃ ▸ mem_univ (devEmb hA ((eD A).symm p))))).mdifferentiableAt (by simp)
        have hda := ((devEmb_spec hA).isometry.1.contMDiffAt
          (((devEmb_spec hA).openEmbedding.toOpenPartialHomeomorph (devEmb hA)).open_source.mem_nhds
            (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source] : (eD A).symm p ∈ ((devEmb_spec hA).openEmbedding.toOpenPartialHomeomorph (devEmb hA)).source))).mdifferentiableAt (by simp)
        have h1 := mfderiv_comp_apply ((eD A).symm p) hd3 hda (A.val.orient.field ((eD A).symm p))
        rw [hce] at h1; exact h1.symm
      have h := (hiso D₃).2.2 (devEmb hA ((eD A).symm p)) (heD_src D₃ ▸ mem_univ _)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb hA) ((eD A).symm p) (A.val.orient.field ((eD A).symm p)))
        (D₃.val.orient.field (devEmb hA ((eD A).symm p)))
      have hpt_r : eD D₃ (devEmb hA ((eD A).symm p)) = p := by rw [hp_eq, (eD D₃).right_inv (heD_tgt D₃ ▸ h3)]
      have hf3_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D₃) (devEmb hA ((eD A).symm p))
          (D₃.val.orient.field (devEmb hA ((eD A).symm p))) = fD D₃ p := by
        have hcg : ∀ {a b : D₃.val.M}, a = b → mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D₃) a (D₃.val.orient.field a) =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D₃) b (D₃.val.orient.field b) := by rintro _ _ rfl; rfl
        exact hcg hp_eq
      have hcg_g : ∀ {a b : ChainSpace hdim hchain}, a = b → ∀ (u v : V), G.form a u v = G.form b u v := by
        rintro _ _ rfl _ _; rfl
      have h' : G.form p (fD A p) (fD D₃ p) =
          D₃.val.metric.form (devEmb hA ((eD A).symm p))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (devEmb hA) ((eD A).symm p) (A.val.orient.field ((eD A).symm p)))
            (D₃.val.orient.field (devEmb hA ((eD A).symm p))) := by
        rw [hcg_g hpt_r.symm (fD A p : V) (fD D₃ p : V)]
        rw [← hchain_eq, ← hf3_eq]; exact h
      rw [h', D₃.val.metric.symmetric]
      exact (devEmb_spec hA).preserves_orient ((eD A).symm p) (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source])
    have h13_f := hf_push D₁ h13 h₁
    have h23_f := hf_push D₂ h23 h₂
    have hft1 := hfD_tl D₁ p h₁
    have hft2 := hfD_tl D₂ p h₂
    have h2_nz : fD D₂ p ≠ 0 := fun hz => by simp [hz] at hft2
    exact G.pair_neg_of_future (hfD_tl D₃ p h3) hft1 (by rw [G.symmetric]; exact h13_f)
      ⟨hft2.le, by rw [G.symmetric]; exact h23_f.le⟩ h2_nz
  let cone (p : ChainSpace hdim hchain) : Set (TangentSpace 𝓘(ℝ, V) p) :=
    {v | G.form p v v < 0 ∧ G.form p (fD (Quotient.out p).1 p) v < 0}
  have hcone_mem_iff (D : c) (p : ChainSpace hdim hchain) (hp : p ∈ range (chainIn hdim hchain D))
      (v : TangentSpace 𝓘(ℝ, V) p) :
      v ∈ cone p ↔ G.form p v v < 0 ∧ G.form p (fD D p) v < 0 := by
    let D₀ := (Quotient.out p).1
    have hp₀ : p ∈ range (chainIn hdim hchain D₀) := ⟨(Quotient.out p).2, Quotient.out_eq p⟩
    have hv_nz (hv : G.form p v v < 0) : v ≠ 0 := fun hz => by simp [hz] at hv
    refine and_congr_right fun hv => ⟨fun h => ?_, fun h => ?_⟩
    · exact G.pair_neg_of_future (hfD_tl D₀ p hp₀) (hfD_tl D p hp) (hfD_compat D₀ D p hp₀ hp) ⟨hv.le, h.le⟩ (hv_nz hv)
    · exact G.pair_neg_of_future (hfD_tl D p hp) (hfD_tl D₀ p hp₀) (hfD_compat D D₀ p hp hp₀) ⟨hv.le, h.le⟩ (hv_nz hv)
  have hcone_conv (p : ChainSpace hdim hchain) : Convex ℝ (cone p) := by
    let D := (Quotient.out p).1
    have hp : p ∈ range (chainIn hdim hchain D) := ⟨(Quotient.out p).2, Quotient.out_eq p⟩
    intro u hu v hv α β hα hβ hαβ
    by_cases hz : α = 0
    · have hβ1 : β = 1 := by linarith
      subst α; subst β; simpa using hv
    have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hz)
    have hmix := G.future_pair_nonpos (hfD_tl D p hp) ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩
    constructor
    · have heq : G.form p (α • u + β • v) (α • u + β • v) =
          α ^ 2 * G.form p u u + β ^ 2 * G.form p v v + 2 * α * β * G.form p u v := by
        simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, G.symmetric p v u]; ring
      rw [heq]; nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hαp) hu.1,
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β) hv.1.le,
        mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * α * β) hmix]
    · simp only [map_add, map_smul, smul_eq_mul]
      linarith [mul_neg_of_pos_of_neg hαp hu.2, mul_nonpos_of_nonneg_of_nonpos hβ hv.2.le]
  have hlocal_sec (p : ChainSpace hdim hchain) :
      ∃ U ∈ 𝓝 p, ∃ s : (q : ChainSpace hdim hchain) → TangentSpace 𝓘(ℝ, V) q,
        ContMDiffOn 𝓘(ℝ, V) (𝓘(ℝ, V)).tangent ∞ (fun q => TotalSpace.mk' V q (s q)) U ∧
          ∀ q ∈ U, s q ∈ cone q := by
    let D := (Quotient.out p).1
    have hp : p ∈ range (chainIn hdim hchain D) := ⟨(Quotient.out p).2, Quotient.out_eq p⟩
    have : LocallyCompactSpace D.val.M := ChartedSpace.locallyCompactSpace V D.val.M
    obtain ⟨XD, hXD_sm, hXD_ft⟩ := CauchySplitting.exists_smooth_timelike_field D.val.orient
    refine ⟨range (chainIn hdim hchain D), (chainIn_isOpenEmbedding hdim hchain D).isOpen_range.mem_nhds hp,
      fun q => (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) ((eD D).symm q) (XD ((eD D).symm q)) : V), ?_, fun q hq => ?_⟩
    · intro q hq
      have h1 := (((hsm D).contMDiffAt ((eD D).open_source.mem_nhds (heD_src D ▸ mem_univ ((eD D).symm q)))).contMDiffAt_tangentMap
        (X := TotalSpace.mk' V ((eD D).symm q) (XD ((eD D).symm q))) (m := ∞) (by simp)).comp q
        ((hXD_sm ((eD D).symm q)).comp q ((hsm_i D).contMDiffAt ((eD D).open_target.mem_nhds (heD_tgt D ▸ hq))))
      refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(chainIn_isOpenEmbedding hdim hchain D).isOpen_range.mem_nhds hq] with r hr
      exact TotalSpace.ext ((eD D).right_inv (heD_tgt D ▸ hr)).symm HEq.rfl
    · have hq_r : eD D ((eD D).symm q) = q := (eD D).right_inv (heD_tgt D ▸ hq)
      have hmem : ∀ (v : TangentSpace 𝓘(ℝ, V) q), (v : V) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) ((eD D).symm q) (XD ((eD D).symm q)) → v ∈ cone q := by
        intro v hv; rw [hcone_mem_iff D q hq]
        have hp' := (hiso D).2.2 ((eD D).symm q) (heD_src D ▸ mem_univ _)
        have hcg_g : ∀ {a b : ChainSpace hdim hchain}, a = b → ∀ (u w : V), G.form a u w = G.form b u w := by
          rintro _ _ rfl _ _; rfl
        have h1 : G.form q v v = D.val.metric.form ((eD D).symm q) (XD ((eD D).symm q)) (XD ((eD D).symm q)) := by
          rw [hv]; exact (hcg_g hq_r _ _).symm.trans (hp' _ _)
        have h2 : G.form q (fD D q) v = D.val.metric.form ((eD D).symm q) (D.val.orient.field ((eD D).symm q)) (XD ((eD D).symm q)) := by
          rw [hv]; exact (hcg_g hq_r _ _).symm.trans (hp' _ _)
        exact ⟨h1.trans_lt (hXD_ft _).1, h2.trans_lt (hXD_ft _).2⟩
      exact hmem _ rfl
  have : LocallyCompactSpace (ChainSpace hdim hchain) := ChartedSpace.locallyCompactSpace V (ChainSpace hdim hchain)
  obtain ⟨X_gl, hX_gl⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, V) (TangentSpace 𝓘(ℝ, V) : ChainSpace hdim hchain → Type _) cone hcone_conv hlocal_sec
  let T : TimeOrientation G :=
    { field := fun p => X_gl p
      continuous := X_gl.contMDiff.continuous
      timelike := fun p => (hX_gl p).1 }
  have hori (D : c) : D.val.orient.Preserves T (eD D) := fun x _ => by
    have hp : eD D x ∈ range (chainIn hdim hchain D) := by rw [heD_coe]; exact mem_range_self x
    have h := (hcone_mem_iff D (eD D x) hp (X_gl (eD D x))).1 (hX_gl (eD D x))
    have hcg : ∀ {a b : D.val.M}, a = b → mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) a (D.val.orient.field a) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) b (D.val.orient.field b) := by rintro _ _ rfl; rfl
    have heq_f : fD D (eD D x) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) x (D.val.orient.field x) :=
      hcg ((eD D).left_inv (heD_src D ▸ mem_univ x))
    rw [heq_f] at h; rw [G.symmetric]; exact h.2
  exact ⟨T, hori⟩

/-- Every nonempty chain of small globally hyperbolic vacuum developments admits an
upper bound in `GHDevelopment.{0, uX, uS, uV} a V` under `devLE`. -/
theorem chain_upper_bound (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    {c : Set (GHDevelopment.{0, uX, uS, uV} a V)}
    (hc_ne : c.Nonempty) (hchain : IsChain devLE c) :
    ∃ D_lim : GHDevelopment.{0, uX, uS, uV} a V, ∀ D ∈ c, devLE D D_lim := by
  classical
  let := chainChartedSpace hdim hchain
  have := chainIsManifold hdim hchain
  have := chainSpace_t2 hdim hchain
  have := chainSpace_connected hdim hc_ne hchain
  have := chainSpace_secondCountable hdim hc_ne hchain
  have hdom_pair (D₁ D₂ : c) : ∃ D₃ : c, devLE D₁.val D₃.val ∧ devLE D₂.val D₃.val := by
    by_cases heq : D₁.val = D₂.val
    · exact ⟨D₂, heq ▸ devLE_refl _, devLE_refl _⟩
    · rcases hchain D₁.property D₂.property heq with h | h
      · exact ⟨D₂, h, devLE_refl _⟩
      · exact ⟨D₁, devLE_refl _, h⟩
  let eD (D : c) : OpenPartialHomeomorph D.val.M (ChainSpace hdim hchain) :=
    (chainIn_isOpenEmbedding hdim hchain D).toOpenPartialHomeomorph (chainIn hdim hchain D)
  have heD_src (D : c) : (eD D).source = univ := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have heD_tgt (D : c) : (eD D).target = range (chainIn hdim hchain D) :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  have heD_coe (D : c) (x : D.val.M) : (eD D) x = chainIn hdim hchain D x :=
    congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) x
  have hsm (D : c) : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (eD D : D.val.M → ChainSpace hdim hchain) (eD D).source :=
    fun x _ => (funext (heD_coe D) ▸ chainIn_contMDiff hdim hchain D x).contMDiffWithinAt
  have hsm_i (D : c) : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ((eD D).symm : ChainSpace hdim hchain → D.val.M) (eD D).target :=
    chainIn_symm_contMDiffOn hdim hchain D
  obtain ⟨G, hiso⟩ := chainLimit_metric hdim hc_ne hchain
  obtain ⟨T, hori⟩ := chainLimit_orient hdim hc_ne hchain G hiso
  -- Shrink `ChainSpace` to `M₀ : Type 0` via `exists_inj_set_nat`.
  obtain ⟨f_inj, hf_inj⟩ := exists_inj_set_nat (ChainSpace hdim hchain)
  let M₀ : Type 0 := range f_inj
  let eq₀ : ChainSpace hdim hchain ≃ M₀ := Equiv.ofInjective f_inj hf_inj
  let top₀ : TopologicalSpace M₀ := TopologicalSpace.induced eq₀.symm inferInstance
  let he₀ : ChainSpace hdim hchain ≃ₜ M₀ :=
    { toEquiv := eq₀
      continuous_toFun := continuous_induced_rng.mpr (by simpa using continuous_id)
      continuous_invFun := continuous_induced_dom }
  let chart₀ : ChartedSpace V M₀ :=
    { atlas := (fun ch => he₀.symm.toOpenPartialHomeomorph.trans ch) '' atlas V (ChainSpace hdim hchain)
      chartAt := fun y => he₀.symm.toOpenPartialHomeomorph.trans (chartAt V (he₀.symm y))
      mem_chart_source := fun y => ⟨mem_univ y, mem_chart_source V (he₀.symm y)⟩
      chart_mem_atlas := fun y => ⟨chartAt V (he₀.symm y), chart_mem_atlas V (he₀.symm y), rfl⟩ }
  have : HasGroupoid M₀ (contDiffGroupoid ∞ 𝓘(ℝ, V)) := ⟨by
    rintro _ _ ⟨ch₁, hch₁, rfl⟩ ⟨ch₂, hch₂, rfl⟩
    change (he₀.symm.toOpenPartialHomeomorph.trans ch₁).symm.trans
      (he₀.symm.toOpenPartialHomeomorph.trans ch₂) ∈ contDiffGroupoid ∞ 𝓘(ℝ, V)
    have hcomp := HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, V)) hch₁ hch₂
    have heq : (he₀.symm.toOpenPartialHomeomorph.trans ch₁).symm.trans
        (he₀.symm.toOpenPartialHomeomorph.trans ch₂) = ch₁.symm.trans ch₂ :=
      OpenPartialHomeomorph.ext _ _ (fun z => by change ch₂ (he₀.symm (he₀ (ch₁.symm z))) = ch₂ (ch₁.symm z); simp)
        (fun z => by change ch₁ (he₀.symm (he₀ (ch₂.symm z))) = ch₁ (ch₂.symm z); simp) (by ext z; simp)
    rw [heq]; exact hcomp⟩
  have man₀ : IsManifold 𝓘(ℝ, V) ∞ M₀ := ⟨⟩
  have t2₀ : T2Space M₀ :=
    ⟨fun x y hne => by
      obtain ⟨U, W, hU, hW, hx, hy, hd⟩ := t2_separation (he₀.symm.injective.ne hne)
      exact ⟨he₀.symm ⁻¹' U, he₀.symm ⁻¹' W, hU.preimage he₀.symm.continuous,
        hW.preimage he₀.symm.continuous, hx, hy, hd.preimage he₀.symm⟩⟩
  have sc₀ : SecondCountableTopology M₀ := he₀.symm.isInducing.secondCountableTopology
  have conn₀ : ConnectedSpace M₀ :=
    { isPreconnected_univ := by simpa [he₀.surjective.range_eq] using isPreconnected_univ.image he₀ he₀.continuous.continuousOn
      toNonempty := Nonempty.map he₀ inferInstance }
  have hhe_sm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (he₀ : ChainSpace hdim hchain → M₀) := by
    rw [contMDiff_iff]; refine ⟨he₀.continuous, fun x y => ?_⟩
    have hcd := (contMDiff_iff.1 (contMDiff_id (I := 𝓘(ℝ, V)) (M := ChainSpace hdim hchain) (n := ∞))).2 x (he₀.symm y)
    have heq_s : (extChartAt 𝓘(ℝ, V) x).target ∩ (extChartAt 𝓘(ℝ, V) x).symm ⁻¹' (he₀ ⁻¹' (extChartAt 𝓘(ℝ, V) y).source) =
        (extChartAt 𝓘(ℝ, V) x).target ∩ (extChartAt 𝓘(ℝ, V) x).symm ⁻¹' (_root_.id ⁻¹' (extChartAt 𝓘(ℝ, V) (he₀.symm y)).source) := by
      ext w; simp only [extChartAt_source, extChartAt_target, mem_inter_iff, mem_preimage, id_eq]
      exact and_congr_right fun _ => by show he₀ _ ∈ (he₀.symm.toOpenPartialHomeomorph.trans (chartAt V (he₀.symm y))).source ↔ _; simp
    rw [heq_s]; exact hcd.congr fun w _ => by show chartAt V (he₀.symm y) (he₀.symm (he₀ _)) = _; simp
  have hhe_sym_sm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (he₀.symm : M₀ → ChainSpace hdim hchain) := by
    rw [contMDiff_iff]; refine ⟨he₀.symm.continuous, fun x y => ?_⟩
    have hcd := (contMDiff_iff.1 (contMDiff_id (I := 𝓘(ℝ, V)) (M := ChainSpace hdim hchain) (n := ∞))).2 (he₀.symm x) y
    have heq_s : (extChartAt 𝓘(ℝ, V) x).target ∩ (extChartAt 𝓘(ℝ, V) x).symm ⁻¹' (he₀.symm ⁻¹' (extChartAt 𝓘(ℝ, V) y).source) =
        (extChartAt 𝓘(ℝ, V) (he₀.symm x)).target ∩ (extChartAt 𝓘(ℝ, V) (he₀.symm x)).symm ⁻¹' (_root_.id ⁻¹' (extChartAt 𝓘(ℝ, V) y).source) := by
      ext w; simp only [extChartAt_source, extChartAt_target, mem_inter_iff, mem_preimage, id_eq,
        modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe, range_id, mem_univ, and_true]
      exact and_congr (by show w ∈ (he₀.symm.toOpenPartialHomeomorph.trans (chartAt V (he₀.symm x))).target ↔ _; simp)
        (by show he₀.symm ((he₀.symm.toOpenPartialHomeomorph.trans (chartAt V (he₀.symm x))).symm w) ∈ _ ↔ _; simp)
    rw [heq_s]; exact hcd.congr fun w _ => by show chartAt V y (he₀.symm (he₀ _)) = _; simp
  -- Push metric `G` and orientation `T` to `M₀`.
  let G₀ : LorentzianMetric 𝓘(ℝ, V) M₀ :=
    { form := fun p =>
        let L : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p
        let B : V →L[ℝ] V →L[ℝ] ℝ := G.form (he₀.symm p)
        ((B.comp L).flip.comp L).flip
      symmetric := fun p v w => G.symmetric (he₀.symm p) _ _
      nondegenerate := fun p v₁ v₂ h => by
        have hd1 := (hhe_sm (he₀.symm p)).mdifferentiableAt (by simp)
        have hd2 := (hhe_sym_sm p).mdifferentiableAt (by simp)
        have hbij_inj : Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p) := fun u w huw => by
          have hz (z : V) : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀ (he₀.symm p) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p z) = z := by
            have hev : (he₀ : ChainSpace hdim hchain → M₀) ∘ he₀.symm = _root_.id := funext he₀.apply_symm_apply
            have hc := mfderiv_comp_apply p hd1 hd2 z
            rw [hev, mfderiv_id] at hc; exact hc.symm
          rw [← hz u, ← hz w, huw]
        have hbij_surj : Function.Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p) := fun w => by
          refine ⟨mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀ (he₀.symm p) w, ?_⟩
          have hd2' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm (he₀ (he₀.symm p)) := by rw [he₀.apply_symm_apply]; exact hd2
          have hev : (he₀.symm : M₀ → ChainSpace hdim hchain) ∘ he₀ = _root_.id := funext he₀.symm_apply_apply
          have hc := mfderiv_comp_apply (he₀.symm p) hd2' hd1 w
          rw [hev, mfderiv_id] at hc
          have hcg : ∀ {a b : M₀}, a = b → ∀ (u : V), mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm a u = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm b u := by
            rintro _ _ rfl _; rfl
          exact (hcg (he₀.apply_symm_apply p).symm _).trans hc.symm
        apply hbij_inj
        apply G.nondegenerate (he₀.symm p)
        ext w; obtain ⟨u, hu⟩ := hbij_surj w
        have h' := congrArg (fun L => L u) h
        change G.form (he₀.symm p) _ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p u) =
          G.form (he₀.symm p) _ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p u) at h'
        rwa [hu] at h'
      smooth_form := AtlasChart.bilinearSection_smooth_of_fields (fun p => let L : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p; let B : V →L[ℝ] V →L[ℝ] ℝ := G.form (he₀.symm p); ((B.comp L).flip.comp L).flip) fun ch hch p hp u v => by
        let ch' := he₀.toOpenPartialHomeomorph.trans ch
        have hch' : ch' ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ (ChainSpace hdim hchain) :=
          OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn ch'
            (fun z hz => ((contMDiffAt_of_mem_maximalAtlas hch hz.2).comp z (hhe_sm z)).contMDiffWithinAt)
            (fun w hw => ((hhe_sym_sm (ch.symm w)).comp w (contMDiffAt_symm_of_mem_maximalAtlas hch hw.1)).contMDiffWithinAt)
        have hpull (q : M₀) (hq : q ∈ ch.source) (w : V) :
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm q (AtlasChart.field ch w q) = AtlasChart.field ch' w (he₀.symm q) := by
          have hq' : he₀.symm q ∈ ch'.source := ⟨mem_univ _, by simpa using hq⟩
          have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch' (he₀.symm q) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm q (AtlasChart.field ch w q)) = w := by
            have hd1 := (hhe_sm (he₀.symm q)).mdifferentiableAt (by simp)
            have hd2 := (hhe_sym_sm q).mdifferentiableAt (by simp)
            have hdc := (contMDiffAt_of_mem_maximalAtlas hch hq).mdifferentiableAt (by simp)
            have hc1 := mfderiv_comp_apply (he₀.symm q) (by simpa using hdc) hd1 (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm q (AtlasChart.field ch w q))
            have hc2 := mfderiv_comp_apply q hd1 hd2 (AtlasChart.field ch w q)
            have hev : (he₀ : ChainSpace hdim hchain → M₀) ∘ he₀.symm = _root_.id := funext he₀.apply_symm_apply
            rw [hev, mfderiv_id] at hc2
            change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ((ch : M₀ → V) ∘ he₀) (he₀.symm q) _ = w
            rw [hc1]; rw [show (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀ (he₀.symm q)) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm q (AtlasChart.field ch w q)) = AtlasChart.field ch w q from by rw [← hc2]; rfl]
            have hcg : ∀ {a b : M₀}, a = b → mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch a (AtlasChart.field ch w q) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch b (AtlasChart.field ch w q) := by rintro _ _ rfl; rfl
            exact (hcg (he₀.apply_symm_apply q)).trans (AtlasChart.push_field ch hch w hq)
          have hbij := AtlasChart.deriv_invertible ch' hch' hq'
          apply hbij.injective
          rw [h1, AtlasChart.push_field ch' hch' w hq']
        have hcomp := (AtlasChart.metricField_smooth G.toPseudoRiemannianMetric ch' hch' ⟨mem_univ _, by simpa using hp⟩ u v).comp p (hhe_sym_sm p)
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [ch.open_source.mem_nhds hp] with q hq
        change G.form (he₀.symm q) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm q (AtlasChart.field ch u q))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm q (AtlasChart.field ch v q)) = _
        rw [hpull q hq u, hpull q hq v]; rfl
      index_one := fun p => by
        obtain ⟨t₀, ht₀, hpos⟩ := G.index_one (he₀.symm p)
        let t := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀ (he₀.symm p) t₀
        have ht_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p t = t₀ := by
          have hd1 := (hhe_sm (he₀.symm p)).mdifferentiableAt (by simp)
          have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm (he₀ (he₀.symm p)) := by rw [he₀.apply_symm_apply]; exact (hhe_sym_sm p).mdifferentiableAt (by simp)
          have hc := mfderiv_comp_apply (he₀.symm p) hd2 hd1 t₀
          have hev : (he₀.symm : M₀ → ChainSpace hdim hchain) ∘ he₀ = _root_.id := funext he₀.symm_apply_apply
          rw [hev, mfderiv_id] at hc
          have hcg : ∀ {a b : M₀}, a = b → ∀ (u : V), mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm a u = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm b u := by
            rintro _ _ rfl _; rfl
          exact (hcg (he₀.apply_symm_apply p).symm _).trans hc.symm
        refine ⟨t, by change G.form (he₀.symm p) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p t) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p t) = -1; rw [ht_eq]; exact ht₀, fun u hu hne => ?_⟩
        refine hpos (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p u) (by change G.form (he₀.symm p) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p t) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p u) = 0 at hu; rw [ht_eq] at hu; exact hu) ?_
        intro hz; apply hne
        have hd1 := (hhe_sm (he₀.symm p)).mdifferentiableAt (by simp)
        have hd2 := (hhe_sym_sm p).mdifferentiableAt (by simp)
        have hc := mfderiv_comp_apply p hd1 hd2 u
        have hev : (he₀ : ChainSpace hdim hchain → M₀) ∘ he₀.symm = _root_.id := funext he₀.apply_symm_apply
        rw [hev, mfderiv_id] at hc
        have h0 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀ (he₀.symm p)) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p u) = u := by rw [← hc]; rfl
        rw [← h0, hz, map_zero]; rfl }
  let T₀ : TimeOrientation G₀ :=
    { field := fun p => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀ (he₀.symm p) (T.field (he₀.symm p))
      continuous := continuous_iff_continuousAt.2 fun p => by
        have h1 := ((hhe_sm (he₀.symm p)).contMDiffAt_tangentMap
          (X := TotalSpace.mk' V (he₀.symm p) (T.field (he₀.symm p))) (m := ∞) (by simp)).continuousAt
        have hcomp : ContinuousAt (fun q : M₀ => tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) he₀ (TotalSpace.mk' V (he₀.symm q) (T.field (he₀.symm q)))) p :=
          ContinuousAt.comp (g := tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) he₀) (f := fun q : M₀ => TotalSpace.mk' V (he₀.symm q) (T.field (he₀.symm q))) h1 (T.continuous.continuousAt.comp he₀.symm.continuous.continuousAt)
        exact hcomp.congr (Filter.Eventually.of_forall fun q => TotalSpace.ext (he₀.apply_symm_apply q) HEq.rfl)
      timelike := fun p => by
        change G.form (he₀.symm p) _ _ < 0
        have hd1 := (hhe_sm (he₀.symm p)).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm (he₀ (he₀.symm p)) := by rw [he₀.apply_symm_apply]; exact (hhe_sym_sm p).mdifferentiableAt (by simp)
        have hc := mfderiv_comp_apply (he₀.symm p) hd2 hd1 (T.field (he₀.symm p))
        have hev : (he₀.symm : M₀ → ChainSpace hdim hchain) ∘ he₀ = _root_.id := funext he₀.symm_apply_apply
        rw [hev, mfderiv_id] at hc
        have hcg : ∀ {a b : M₀}, a = b → ∀ (u : V), mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm a u = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm b u := by
          rintro _ _ rfl _; rfl
        have ht_eq := (hcg (he₀.apply_symm_apply p).symm _).trans hc.symm
        have htl := T.timelike (he₀.symm p)
        have hval : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀ (he₀.symm p) (T.field (he₀.symm p))) : V) = T.field (he₀.symm p) := ht_eq
        exact (show G.form (he₀.symm p) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀ (he₀.symm p) (T.field (he₀.symm p)))) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀ (he₀.symm p) (T.field (he₀.symm p)))) = G.form (he₀.symm p) (T.field (he₀.symm p)) (T.field (he₀.symm p)) from congrArg₂ (fun u v : V => G.form (he₀.symm p) u v) hval hval).trans_lt htl }
  -- Embeddings `emb D := he₀ ∘ chainIn D : D.val.M → M₀`.
  let emb (D : c) : D.val.M → M₀ := he₀ ∘ chainIn hdim hchain D
  have hopen (D : c) : Topology.IsOpenEmbedding (emb D) :=
    he₀.isOpenEmbedding.comp (chainIn_isOpenEmbedding hdim hchain D)
  let eM (D : c) : OpenPartialHomeomorph D.val.M M₀ := (hopen D).toOpenPartialHomeomorph (emb D)
  have heM_coe (D : c) (x : D.val.M) : eM D x = emb D x := congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ (hopen D)) x
  have hisoM (D : c) : D.val.metric.IsLocalIsometry G₀ (eM D) := by
    refine ⟨fun x _ => ((hhe_sm _).comp x (chainIn_contMDiff hdim hchain D x)).contMDiffWithinAt,
      fun p hp => by
        have h1 : (eM D).symm p = (eD D).symm (he₀.symm p) := by
          apply (chainIn_isOpenEmbedding hdim hchain D).injective
          apply he₀.injective
          change emb D ((eM D).symm p) = he₀ (eD D ((eD D).symm (he₀.symm p)))
          rw [← heM_coe, (eM D).right_inv hp, (eD D).right_inv (by
            obtain ⟨x, hx⟩ := (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ (hopen D)) ▸ hp
            rw [heD_tgt]; exact ⟨x, he₀.injective (hx.trans (he₀.apply_symm_apply p).symm)⟩), he₀.apply_symm_apply]
        have hsm_i' : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ((eD D).symm ∘ he₀.symm) p :=
          ((hsm_i D).contMDiffAt ((eD D).open_target.mem_nhds (by
            obtain ⟨x, hx⟩ := (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ (hopen D)) ▸ hp
            rw [heD_tgt]; exact ⟨x, he₀.injective (hx.trans (he₀.apply_symm_apply p).symm)⟩))).comp p (hhe_sym_sm p)
        refine (hsm_i'.congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [(eM D).open_target.mem_nhds hp] with q hq
        apply (chainIn_isOpenEmbedding hdim hchain D).injective; apply he₀.injective
        change emb D ((eM D).symm q) = he₀ (eD D ((eD D).symm (he₀.symm q)))
        rw [← heM_coe, (eM D).right_inv hq, (eD D).right_inv (by
          obtain ⟨x, hx⟩ := (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ (hopen D)) ▸ hq
          rw [heD_tgt]; exact ⟨x, he₀.injective (hx.trans (he₀.apply_symm_apply q).symm)⟩), he₀.apply_symm_apply],
      fun x _ v w => by
        change G.form (he₀.symm (he₀ (chainIn hdim hchain D x))) _ _ = _
        have hmf (u : V) :
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm (eM D x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eM D) x u) =
              mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) x u := by
          have hd1 := (hhe_sym_sm (eM D x)).mdifferentiableAt (by simp)
          have hd2 := ((hhe_sm _).comp x (chainIn_contMDiff hdim hchain D x)).mdifferentiableAt (by simp)
          have h := mfderiv_comp_apply x hd1 (show MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (eM D) x from by rwa [show (eM D : D.val.M → M₀) = emb D from funext (heM_coe D)]) u
          have hev : (he₀.symm : M₀ → ChainSpace hdim hchain) ∘ (eM D) = eD D := funext fun z => by
            rw [Function.comp_apply, heM_coe, heD_coe]; exact he₀.symm_apply_apply _
          rw [hev] at h; exact h.symm
        have hcgG : ∀ {a b : ChainSpace hdim hchain}, a = b → ∀ (u₁ u₂ : V), G.form a u₁ u₂ = G.form b u₁ u₂ := by rintro _ _ rfl _ _; rfl
        have hpt_eq : he₀.symm (he₀ (chainIn hdim hchain D x)) = eD D x := (he₀.symm_apply_apply _).trans (heD_coe D x).symm
        exact (hcgG hpt_eq _ _).trans ((congrArg₂ (fun u₁ u₂ : V => G.form (eD D x) u₁ u₂) (hmf v) (hmf w)).trans ((hiso D).2.2 x (heD_src D ▸ mem_univ x) v w))⟩
  have horiM (D : c) : D.val.orient.Preserves T₀ (eM D) := fun x _ => by
    change G.form (he₀.symm (eM D x))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm (eM D x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀ (he₀.symm (eM D x)) (T.field (he₀.symm (eM D x)))))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm (eM D x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eM D) x (D.val.orient.field x))) < 0
    have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm (eM D x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀ (he₀.symm (eM D x)) (T.field (he₀.symm (eM D x)))) =
        T.field (he₀.symm (eM D x)) := by
      have hd1 := (hhe_sm (he₀.symm (eM D x))).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm (he₀ (he₀.symm (eM D x))) := by rw [he₀.apply_symm_apply]; exact (hhe_sym_sm _).mdifferentiableAt (by simp)
      have hc := mfderiv_comp_apply (he₀.symm (eM D x)) hd2 hd1 (T.field (he₀.symm (eM D x)))
      have hev : (he₀.symm : M₀ → ChainSpace hdim hchain) ∘ he₀ = _root_.id := funext he₀.symm_apply_apply
      rw [hev, mfderiv_id] at hc
      have hcg : ∀ {a b : M₀}, a = b → ∀ (u : V), mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm a u = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm b u := by
        rintro _ _ rfl _; rfl
      exact (hcg (he₀.apply_symm_apply _).symm _).trans hc.symm
    have h2 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) he₀.symm (eM D x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eM D) x (D.val.orient.field x)) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) x (D.val.orient.field x) := by
      have hd1 := (hhe_sym_sm (eM D x)).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (eM D) x := by
        rw [show (eM D : D.val.M → M₀) = emb D from funext (heM_coe D)]
        exact ((hhe_sm _).comp x (chainIn_contMDiff hdim hchain D x)).mdifferentiableAt (by simp)
      have hc := mfderiv_comp_apply x hd1 hd2 (D.val.orient.field x)
      have hev : (he₀.symm : M₀ → ChainSpace hdim hchain) ∘ (eM D) = eD D := funext fun z => by
        rw [Function.comp_apply, heM_coe, heD_coe]; exact he₀.symm_apply_apply _
      rw [hev] at hc; exact hc.symm
    rw [h1, h2]
    have h0 := hori D x (heD_src D ▸ mem_univ x)
    have heq_pt : he₀.symm (eM D x) = eD D x := by rw [heM_coe, heD_coe]; exact he₀.symm_apply_apply _
    have hcg_all : ∀ {a b : ChainSpace hdim hchain}, a = b → G.form a (T.field a) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) x (D.val.orient.field x)) = G.form b (T.field b) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (eD D) x (D.val.orient.field x)) := by rintro _ _ rfl; rfl
    rw [hcg_all heq_pt]; exact h0
  -- Transport marking from `D₀`, extract countable subcover, apply `gh_of_cauchy_cover`.
  let D₀ : c := ⟨hc_ne.some, hc_ne.some_mem⟩
  obtain ⟨m₀, hm₀_map, hm₀_norm, hfut₀, hfirst₀, hsecond₀⟩ :=
    transportMarking D₀.val (hopen D₀) (hisoM D₀) (horiM D₀)
  have hmark (D : c) (s : S) : emb D (D.val.marking.map s) = m₀.map s := by
    rw [hm₀_map]; apply congrArg he₀
    obtain ⟨D₃, h1, h2⟩ := hdom_pair D D₀
    exact (chainIn_eq_iff hdim hchain D D₀ _ _).2
      ⟨D₃, h1, h2, ((devEmb_spec h1).fixes_marking s).trans ((devEmb_spec h2).fixes_marking s).symm⟩
  have huniv_cov : (⋃ D : c, range (emb D)) = univ := by
    ext q; simp only [mem_iUnion, mem_range, mem_univ, iff_true]
    exact ⟨(Quotient.out (he₀.symm q)).1, (Quotient.out (he₀.symm q)).2,
      by
        have hq : Quotient.mk (chainSetoid hdim hchain) (Quotient.out (he₀.symm q)) = he₀.symm q := Quotient.out_eq _
        calc he₀ (chainIn hdim hchain (Quotient.out (he₀.symm q)).1 (Quotient.out (he₀.symm q)).2)
            = he₀ (he₀.symm q) := congrArg he₀ hq
          _ = q := he₀.apply_symm_apply q⟩
  obtain ⟨c', hc'_count, hc'_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun D : c => range (emb D)) (fun D => (hopen D).isOpen_range)
  have hcov' : (⋃ D : c', range (emb D.val)) = univ := by
    ext q; simp only [mem_iUnion, Subtype.exists]
    have h := (Set.ext_iff.1 hc'_cov q).trans (Set.ext_iff.1 huniv_cov q)
    exact ⟨fun _ => trivial, fun _ => by
      obtain ⟨D, hD, hq⟩ := mem_iUnion₂.1 (h.mpr trivial)
      exact ⟨D.val, D.property, hD, hq⟩⟩
  have hF_compat (i j : c') (x : i.val.val.M) (y : j.val.val.M) (hxy : emb i.val x = emb j.val y) :
      x ∈ i.val.val.orient.chronologicalFuture (range i.val.val.marking.map) ↔
      y ∈ j.val.val.orient.chronologicalFuture (range j.val.val.marking.map) := by
    obtain ⟨D₃, h1, h2⟩ := hdom_pair i.val j.val
    have heq3 : devEmb h1 x = devEmb h2 y :=
      chainIn_injective hdim hchain D₃ ((chainIn_compat hdim hchain h1 x).trans
        ((he₀.injective hxy).trans (chainIn_compat hdim hchain h2 y).symm))
    constructor
    · rintro ⟨p, ⟨s, rfl⟩, hchr⟩
      have hchr3 := (IsCauchyFixingEmbedding.chronological_iff (devEmb_spec h1) (i.val.val.marking.map s) x).1 hchr
      rw [(devEmb_spec h1).fixes_marking s, heq3] at hchr3
      have hchr2 := (IsCauchyFixingEmbedding.chronological_iff (devEmb_spec h2) (j.val.val.marking.map s) y).2
        (by rwa [(devEmb_spec h2).fixes_marking s])
      exact ⟨j.val.val.marking.map s, mem_range_self s, hchr2⟩
    · rintro ⟨p, ⟨s, rfl⟩, hchr⟩
      have hchr3 := (IsCauchyFixingEmbedding.chronological_iff (devEmb_spec h2) (j.val.val.marking.map s) y).1 hchr
      rw [(devEmb_spec h2).fixes_marking s, ← heq3] at hchr3
      have hchr1 := (IsCauchyFixingEmbedding.chronological_iff (devEmb_spec h1) (i.val.val.marking.map s) x).2
        (by rwa [(devEmb_spec h1).fixes_marking s])
      exact ⟨i.val.val.marking.map s, mem_range_self s, hchr1⟩
  have hP_compat (i j : c') (x : i.val.val.M) (y : j.val.val.M) (hxy : emb i.val x = emb j.val y) :
      x ∈ i.val.val.orient.chronologicalPast (range i.val.val.marking.map) ↔
      y ∈ j.val.val.orient.chronologicalPast (range j.val.val.marking.map) := by
    obtain ⟨D₃, h1, h2⟩ := hdom_pair i.val j.val
    have heq3 : devEmb h1 x = devEmb h2 y :=
      chainIn_injective hdim hchain D₃ ((chainIn_compat hdim hchain h1 x).trans
        ((he₀.injective hxy).trans (chainIn_compat hdim hchain h2 y).symm))
    constructor
    · rintro ⟨p, ⟨s, rfl⟩, hchr⟩
      have hchr3 := (IsCauchyFixingEmbedding.chronological_iff (devEmb_spec h1) x (i.val.val.marking.map s)).1 hchr
      rw [(devEmb_spec h1).fixes_marking s, heq3] at hchr3
      have hchr2 := (IsCauchyFixingEmbedding.chronological_iff (devEmb_spec h2) y (j.val.val.marking.map s)).2
        (by rwa [(devEmb_spec h2).fixes_marking s])
      exact ⟨j.val.val.marking.map s, mem_range_self s, hchr2⟩
    · rintro ⟨p, ⟨s, rfl⟩, hchr⟩
      have hchr3 := (IsCauchyFixingEmbedding.chronological_iff (devEmb_spec h2) y (j.val.val.marking.map s)).1 hchr
      rw [(devEmb_spec h2).fixes_marking s, ← heq3] at hchr3
      have hchr1 := (IsCauchyFixingEmbedding.chronological_iff (devEmb_spec h1) x (i.val.val.marking.map s)).2
        (by rwa [(devEmb_spec h1).fixes_marking s])
      exact ⟨i.val.val.marking.map s, mem_range_self s, hchr1⟩
  let D_lim : GHDevelopment.{0, uX, uS, uV} a V :=
    gh_of_cauchy_cover M₀ G₀ T₀ m₀ hfut₀ hfirst₀ hsecond₀
      (fun i : c' => i.val.val) (fun i : c' => emb i.val) (fun i : c' => hopen i.val)
      hcov' (fun i : c' => hisoM i.val) (fun i : c' => horiM i.val)
      (fun (i : c') s => hmark i.val s) hF_compat hP_compat
  refine ⟨D_lim, fun D hD => ⟨emb ⟨D, hD⟩, ?_⟩⟩
  refine { openEmbedding := hopen ⟨D, hD⟩, isometry := hisoM ⟨D, hD⟩,
           preserves_orient := horiM ⟨D, hD⟩, fixes_marking := hmark ⟨D, hD⟩,
           fixes_normal := fun s => ?_ }
  change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (emb ⟨D, hD⟩) (D.marking.map s) (D.marking.normal s) : V) = m₀.normal s
  rw [hm₀_norm]
  obtain ⟨D₃, h1, h2⟩ := hdom_pair ⟨D, hD⟩ D₀
  have hcomp_emb (A : c) (hA : devLE A.val D₃.val) :
      emb D₃ ∘ devEmb hA = emb A :=
    funext fun x => congrArg he₀ (chainIn_compat hdim hchain hA x)
  have hpush_n (A : c) (hA : devLE A.val D₃.val) :
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (emb D₃) (D₃.val.marking.map s) (D₃.val.marking.normal s) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (emb A) (A.val.marking.map s) (A.val.marking.normal s) := by
    have hd3 := ((hhe_sm (chainIn hdim hchain D₃ (devEmb hA (A.val.marking.map s)))).comp (devEmb hA (A.val.marking.map s)) (chainIn_contMDiff hdim hchain D₃ (devEmb hA (A.val.marking.map s)))).mdifferentiableAt (by simp)
    have hda := ((devEmb_spec hA).isometry.1.contMDiffAt (x := A.val.marking.map s)
      (((devEmb_spec hA).openEmbedding.toOpenPartialHomeomorph (devEmb hA)).open_source.mem_nhds
        (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]))).mdifferentiableAt (by simp)
    have hc := mfderiv_comp_apply (A.val.marking.map s) hd3 hda (A.val.marking.normal s)
    rw [hcomp_emb A hA] at hc
    rw [← (devEmb_spec hA).fixes_normal s]
    have hcg : ∀ {p q : D₃.val.M}, p = q → ∀ (v : V),
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (emb D₃) p v = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (emb D₃) q v := by rintro _ _ rfl _; rfl
    exact (hcg ((devEmb_spec hA).fixes_marking s).symm _).trans hc.symm
  exact (hpush_n ⟨D, hD⟩ h1).symm.trans (hpush_n D₀ h2)

end TruthMines.Core.Geometry.Lorentzian.MGHD
